module

public import Review.SquaresPatternsProof.Tail
public import Review.SquaresVectorsProof.Vectors

@[expose] public section

/-! # Pattern frequencies of the rows, and the completions with one null line -/

noncomputable section
namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain Module MarginMatch
open scoped Classical

lemma core_good {n a : ℕ} {p : ℝ} (n0 : 0 < n) (ha : (a : ℝ) = p * n) {X : Table n n} (h : Core p X) : SquaresLn.Good a X := by
  have nr : (n : ℝ) ≠ 0 := by positivity
  have hp : (a : ℝ) / n = p := by rw [ha]; field_simp
  refine ⟨h.1, fun f g hf hg hd => h.2 ⟨⟨f, hf⟩, ⟨g, hg⟩, ?_⟩⟩
  rw [hp] at hd
  exact hd

lemma good_core {n a : ℕ} {p : ℝ} (n0 : 0 < n) (ha : (a : ℝ) = p * n) {X : Table n n} (h : SquaresLn.Good a X) : Core p X := by
  have nr : (n : ℝ) ≠ 0 := by positivity
  have hp : (a : ℝ) / n = p := by rw [ha]; field_simp
  refine ⟨h.1, ?_⟩
  rintro ⟨f, g, hd⟩
  apply h.2 f g f.injective g.injective
  rw [hp]; exact hd

/-- Few centered rows are independent. -/
lemma rows_indep {n h a : ℕ} {p : ℝ} (hn : h + 2 ≤ n) (ha : (a : ℝ) = p * n) {X : Table n n} (hX : Core p X) (ρ : Fin h ↪ Fin n) :
    LinearIndependent ℚ (cenq a fun l => X (ρ l)) := by
  have hG := core_good (by omega) ha hX
  have nr : (n : ℝ) ≠ 0 := by have : 0 < n := by omega
                              positivity
  have hp : (a : ℝ) / n = p := by rw [ha]; field_simp
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let z : Fin n → ℝ := fun i => ∑ l, if ρ l = i then (c l : ℝ) else 0
  have zr : ∀ l, z (ρ l) = c l := by
    intro l
    simp only [z]
    rw [sum_eq_single l (fun b _ hb => ite_eq_right fun e => hb (ρ.injective e)) (by simp), ite_eq_left rfl]
  have zo : ∀ i, i ∉ univ.map ρ → z i = 0 := by
    intro i hi
    exact sum_eq_zero fun l _ => ite_eq_right fun e => hi (by rw [← e]; simp)
  have k : SquaresLn.Ker a X z := by
    intro k
    rw [← sum_subset (subset_univ (univ.map ρ)) (fun i _ hi => by rw [zo i hi, zero_mul]), sum_map]
    have := congrArg (Rat.cast : ℚ → ℝ) (congrFun hc k)
    rw [Finset.sum_apply] at this
    push_cast at this
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, cenq_real (by omega : 0 < n) ha] at this
    refine Eq.trans (sum_congr rfl fun l _ => ?_) (this.trans (by simp))
    rw [zr, hp]; rfl
  have : 1 < #(univ.map ρ)ᶜ := by rw [card_compl, card_map, card_univ, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨i, hi, j, hj, ij⟩ := one_lt_card.1 this
  have z0 := SquaresLn.kill hG k ij (zo i (mem_compl.1 hi)) (zo j (mem_compl.1 hj))
  intro l
  have : (c l : ℝ) = 0 := (zr l).symm.trans (congrFun z0 _)
  exact_mod_cast this

/-- h distinct rows with an atypical pattern. -/
def BadRows (h : ℕ) {n : ℕ} (γ p : ℝ) (X : Table n n) : Prop := ∃ ρ : Fin h ↪ Fin n, Atyp γ p fun l => X (ρ l)

lemma bad_atyp {n h a : ℕ} {p γ : ℝ} (hn : h + 2 ≤ n) (ha : (a : ℝ) = p * n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X)
    (hX : Core p X) (hb : BadRows h γ p X) : AtypRow h γ p a X := by
  obtain ⟨ρ, h⟩ := hb
  refine ⟨_, fun l => reg.1 (ρ l), rows_indep hn ha hX ρ, h, fun l => ?_⟩
  refine Submodule.subset_span ⟨ρ l, funext fun k => ?_⟩
  exact (cenq_real (by omega) ha _ _ _).symm

lemma atyp_mono {h n : ℕ} {γ γ' p : ℝ} (g : γ' ≤ γ) {x : Fin h → Fin n → Bool} (H : Atyp γ p x) : Atyp γ' p x := by
  obtain ⟨t, ht⟩ := H; exact ⟨t, lt_of_le_of_lt g ht⟩

theorem patterns_rows {η γ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hγ : 0 < γ) (h : ℕ) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (fun X => Core p X ∧ BadRows h γ p X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨c, c0, n₁, H⟩ := atypical_rows hη hη1 (show 0 < min γ 2 by positivity) (min_le_right _ _) h
  refine ⟨c, c0, max n₁ (h + 2), fun n hn p p1 p2 a ha => ?_⟩
  refine le_trans (MarginPairs.pr_mono fun X hX hb => ⟨hb.1, ?_⟩) (H n (by omega) p p1 p2 a ha)
  obtain ⟨ρ, hr⟩ := hb.2
  exact bad_atyp (by omega) ha hX hb.1 ⟨ρ, atyp_mono (min_le_left _ _) hr⟩

theorem patterns_cols {η γ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hγ : 0 < γ) (h : ℕ) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (fun X => Core p X ∧ BadRows h γ p (tr X)) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨c, c0, n₁, H⟩ := patterns_rows hη hη1 hγ h
  refine ⟨c, c0, n₁, fun n hn p p1 p2 a ha => ?_⟩
  refine le_trans ?_ (H n hn p p1 p2 a ha)
  show MarginLowRank.Answer.pr n n a a _ ≤ MarginLowRank.Answer.pr n n a a _
  rw [← pr_tr fun X => Core p X ∧ BadRows h γ p X]
  exact MarginPairs.pr_mono fun X _ h => ⟨core_tr h.1, h.2⟩

/-- A word orthogonal to the null line of X lies, after centering, in the centered row space. -/
lemma row_space {n a : ℕ} {p : ℝ} (n0 : 0 < n) (ha : (a : ℝ) = p * n) {X : Table n n} (reg : MarginLowRank.Answer.Regular a a X) {y : Fin n → Bool}
    (hy : #{k | y k = true} = a) (orth : ∀ x : Fin n → ℝ, (∀ i, ∑ k, (if X i k then (1 : ℝ) else 0) * x k = 0) → ∑ k, (if y k then (1 : ℝ) else 0) * x k = 0) :
    (fun k => (if y k then (1 : ℝ) else 0) - p) ∈ Submodule.span ℝ (Set.range fun i k => (if X i k then (1 : ℝ) else 0) - p) := by
  by_contra hw
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_notMem hw
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℝ, ∀ v, f v = ∑ j, v j * x j := by
    refine ⟨fun j => f (Pi.single j 1), fun v => ?_⟩
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have nr : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, x k := ⟨_, rfl⟩
  -- a word of weight a against x and against x minus its mean
  have shift : ∀ u : Fin n → Bool, #{k | u k = true} = a →
      ∑ k, ((if u k then (1 : ℝ) else 0) - p) * x k = ∑ k, (if u k then (1 : ℝ) else 0) * (x k - S / n) := by
    intro u hu
    have e : ∑ k, (if u k then (1 : ℝ) else 0) = a := by rw [← hu, card_filter]; push_cast; rfl
    simp only [sub_mul, mul_sub, sum_sub_distrib]
    rw [← mul_sum, ← sum_mul, e, ← hS, ha]; field_simp
  apply f0
  rw [hx, shift y hy]
  apply orth
  intro i
  rw [← shift (X i) (reg.1 i), ← hx]
  exact hf (Submodule.subset_span ⟨i, rfl⟩)

/-- Another completion with the same null line is a permutation of the three rows. -/
lemma permuted {n a : ℕ} {p η γ : ℝ} (hη : 0 < η) (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hγ : γ < η ^ 4) (hn : 5 ≤ n) (ha : (a : ℝ) = p * n) {X Y : Table n n}
    (rX : MarginLowRank.Answer.Regular a a X) (rY : MarginLowRank.Answer.Regular a a Y) (hX : Core p X)
    (h3 : ¬ BadRows 3 γ p X) (h4 : ¬ AtypRow 4 γ p a X) (ρ : Fin 3 ↪ Fin n) (off : ∀ i, (∀ m, i ≠ ρ m) → Y i = X i)
    (ker : ∀ x : Fin n → ℝ, (∀ i, ∑ k, (if X i k then (1 : ℝ) else 0) * x k = 0) → ∀ i, ∑ k, (if Y i k then (1 : ℝ) else 0) * x k = 0) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ m, Y (ρ m) = X (ρ (σ m)) := by
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have η1 : η ≤ 1 / 2 := by linarith
  have low : ∀ {h : ℕ} (t : Fin h → Bool), η ^ h ≤ freq p t := by
    intro h t
    calc η ^ h = ∏ _l : Fin h, η := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => hη.le) fun l _ => by split_ifs <;> linarith
  have occurs : ∀ {h : ℕ} (x : Fin h → Fin n → Bool), h ≤ 4 → ¬ Atyp γ p x → ∀ t : Fin h → Bool, ∃ k, ∀ l, x l k = t l := by
    intro h x hh hx t
    by_contra hc
    push Not at hc
    apply hx
    refine ⟨t, ?_⟩
    have : (univ.filter fun k => ∀ l, x l k = t l) = ∅ := filter_eq_empty_iff.2 fun k _ h => by obtain ⟨l, hl⟩ := hc k; exact hl (h l)
    rw [this, card_empty, Nat.cast_zero, zero_div, zero_sub, abs_neg]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    refine lt_of_lt_of_le hγ (le_trans ?_ (low t))
    exact pow_le_pow_of_le_one hη.le (by linarith) hh
  let x : Fin 3 → Fin n → Bool := fun m => X (ρ m)
  let y : Fin 3 → Fin n → Bool := fun m => Y (ρ m)
  have three : ∀ t : Fin 3 → Bool, ∃ k, ∀ l, x l k = t l := occurs x (by norm_num) fun h => h3 ⟨ρ, h⟩
  have xind : LinearIndependent ℚ (cenq a x) := rows_indep (by omega) ha hX ρ
  -- the column sums of the three rows
  have cols : ∀ k, ∑ m, (y m k).toNat = ∑ m, (x m k).toNat := by
    intro k
    have s : ∀ Z : Table n n, #{i | Z i k = true} = ∑ m, (Z (ρ m) k).toNat + ∑ i ∈ (univ.map ρ)ᶜ, (Z i k).toNat := by
      intro Z
      rw [MarginPairs.ones, ← sum_add_sum_compl (univ.map ρ), sum_map]
    have e1 := s X
    have e2 := s Y
    rw [rX.2 k] at e1
    rw [rY.2 k] at e2
    have e3 : ∑ i ∈ (univ.map ρ)ᶜ, (Y i k).toNat = ∑ i ∈ (univ.map ρ)ᶜ, (X i k).toNat := by
      refine sum_congr rfl fun i hi => ?_
      rw [off i fun m e => by rw [mem_compl] at hi; exact hi (by rw [e]; simp)]
    show ∑ m, (Y (ρ m) k).toNat = ∑ m, (X (ρ m) k).toNat
    omega
  have each : ∀ m, ∃ s, y m = x s := by
    intro m
    have dep : ¬ LinearIndependent ℚ (cenq a (Fin.snoc x (y m) : Fin 4 → Fin n → Bool)) := by
      intro li
      apply h4
      refine ⟨_, ?_, li, ?_, ?_⟩
      · intro l
        refine Fin.lastCases ?_ (fun l => ?_) l
        · rw [Fin.snoc_last]; exact rY.1 _
        · rw [Fin.snoc_castSucc]; exact rX.1 _
      · by_contra hty
        obtain ⟨k, hk⟩ := occurs _ le_rfl hty (Fin.snoc (fun _ => false) true : Fin 4 → Bool)
        have a1 := hk (Fin.last 3)
        rw [Fin.snoc_last, Fin.snoc_last] at a1
        have a2 : ∀ l, x l k = false := fun l => by have := hk l.castSucc; rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
        have := cols k
        simp only [a2, Bool.toNat_false, sum_const_zero] at this
        have := sum_eq_zero_iff.1 this m (mem_univ _)
        rw [a1] at this; simp at this
      · intro l
        have eq : (fun k => ((cenq a (Fin.snoc x (y m) : Fin 4 → Fin n → Bool) l k : ℚ) : ℝ)) = fun k => (if (Fin.snoc x (y m) : Fin 4 → Fin n → Bool) l k then (1 : ℝ) else 0) - p :=
          funext fun k => cenq_real n0 ha _ _ _
        rw [eq]
        refine Fin.lastCases ?_ (fun l => ?_) l
        · rw [Fin.snoc_last]
          exact row_space n0 ha rX (rY.1 _) fun z hz => ker z hz _
        · rw [Fin.snoc_castSucc]
          exact Submodule.subset_span ⟨ρ l, rfl⟩
    have sn : cenq a (Fin.snoc x (y m) : Fin 4 → Fin n → Bool) = Fin.snoc (cenq a x) (cenq a (fun _ : Fin 1 => y m) 0) := by
      funext l
      refine Fin.lastCases ?_ (fun l => ?_) l
      · rw [Fin.snoc_last]; funext k; unfold cenq; rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; funext k; unfold cenq; rw [Fin.snoc_castSucc]
    rw [sn, linearIndependent_finSnoc] at dep
    have mem : cenq a (fun _ : Fin 1 => y m) 0 ∈ Submodule.span ℚ (Set.range (cenq a x)) := by
      by_contra h; exact dep ⟨xind, h⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 mem
    obtain ⟨q, hq⟩ : ∃ q : ℚ, ∀ k, (if y m k then (1 : ℚ) else 0) = ∑ l, c l * (if x l k then 1 else 0) + q := by
      refine ⟨(a : ℚ) / n - ∑ l, c l * ((a : ℚ) / n), fun k => ?_⟩
      have := congrFun hc k
      rw [Finset.sum_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul, cenq, mul_sub, sum_sub_distrib] at this
      linarith
    have colm : ∀ k (b : Bool), (∀ l, x l k = b) → y m k = b := by
      intro k b hb
      have := cols k
      simp only [hb] at this
      cases b
      · have := sum_eq_zero_iff.1 (this.trans (by simp)) m (mem_univ _)
        cases h : y m k
        · rfl
        · rw [h] at this; simp at this
      · cases h : y m k
        · exfalso
          have h1 : ∑ m', (y m' k).toNat < ∑ _m' : Fin 3, 1 := by
            refine sum_lt_sum (fun i _ => Bool.toNat_le _) ⟨m, mem_univ _, by rw [h]; simp⟩
          rw [this] at h1; simp at h1
        · rfl
    have q0 : q = 0 := by
      obtain ⟨k, hk⟩ := three fun _ => false
      have := hq k
      rw [colm k false hk] at this
      simp only [hk] at this; simpa using this.symm
    have c1 : ∑ l, c l = 1 := by
      obtain ⟨k, hk⟩ := three fun _ => true
      have := hq k
      rw [colm k true hk, q0] at this
      simp only [hk] at this; simpa using this.symm
    have c01 : ∀ l, c l = 0 ∨ c l = 1 := by
      intro l
      obtain ⟨k, hk⟩ := three fun l' => decide (l' = l)
      have := hq k
      rw [q0] at this
      simp only [hk] at this
      simp only [decide_eq_true_eq, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, add_zero] at this
      rw [← this]; split_ifs <;> simp
    obtain ⟨s, hs⟩ : ∃ s, c s = 1 := by
      by_contra h; push Not at h
      have : ∑ l, c l = 0 := sum_eq_zero fun l _ => (c01 l).resolve_right (h l)
      rw [c1] at this; exact one_ne_zero this
    have rest : ∀ l, l ≠ s → c l = 0 := by
      intro l hl
      refine (c01 l).resolve_right fun h => ?_
      have : c s + c l ≤ ∑ l, c l := by
        rw [← sum_pair hl.symm]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by rcases c01 i with h | h <;> rw [h] <;> norm_num
      rw [c1, hs, h] at this; norm_num at this
    refine ⟨s, funext fun k => ?_⟩
    have := hq k
    rw [q0, sum_eq_single s (fun l _ hl => by rw [rest l hl, zero_mul]) (by simp), hs, one_mul, add_zero] at this
    cases h1 : y m k <;> cases h2 : x s k <;> simp [h1, h2] at this ⊢
  choose σ hσ using each
  have sur : Function.Surjective σ := by
    intro m
    obtain ⟨k, hk⟩ := three fun l' => decide (l' = m)
    have := cols k
    simp only [hk, hσ] at this
    by_contra hc
    push Not at hc
    have z : ∀ m', (decide (σ m' = m)).toNat = 0 := fun m' => by simp [hc m']
    have o : ∑ l' : Fin 3, (decide (l' = m)).toNat = 1 := by
      rw [sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]; simp
    rw [o] at this
    simp only [z, sum_const_zero] at this
    exact absurd this (by norm_num)
  exact ⟨Equiv.ofBijective σ (Finite.surjective_iff_bijective.1 sur), fun m => hσ m⟩

/-- A completion of three rows with the same null line that is no permutation. -/
def Other {n : ℕ} (a : ℕ) (X : Table n n) : Prop :=
  ∃ (ρ : Fin 3 ↪ Fin n) (Y : Table n n), MarginLowRank.Answer.Regular a a Y ∧ (∀ i, (∀ m, i ≠ ρ m) → Y i = X i) ∧
    (∀ x : Fin n → ℝ, (∀ i, ∑ k, (if X i k then (1 : ℝ) else 0) * x k = 0) → ∀ i, ∑ k, (if Y i k then (1 : ℝ) else 0) * x k = 0) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ m, Y (ρ m) = X (ρ (σ m))

theorem others_rare {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (fun X => Core p X ∧ Other a X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  have g0 : 0 < η ^ 4 / 2 := by positivity
  have g1 : η ^ 4 / 2 < η ^ 4 := by linarith
  have g2 : η ^ 4 / 2 ≤ 2 := by
    have : η ^ 4 ≤ 1 := pow_le_one₀ hη.le (by linarith)
    linarith
  obtain ⟨c₁, c1, n₁, H1⟩ := patterns_rows hη hη1 g0 3
  obtain ⟨c₂, c2, n₂, H2⟩ := atypical_rows hη hη1 g0 g2 4
  obtain ⟨c, hc'⟩ : ∃ x, x = min c₁ c₂ := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc']; positivity
  refine ⟨c / 2, by positivity, max n₁ (max n₂ (max 5 ⌈2 / c⌉₊)), fun n hn p p1 p2 a ha => ?_⟩
  have b1 := H1 n (by omega) p p1 p2 a ha
  have b2 := H2 n (by omega) p p1 p2 a ha
  have un := pr_or (m := n) (n := n) (a := a) (c := a) (E := fun X => Core p X ∧ Other a X)
    (F := fun X => Core p X ∧ BadRows 3 (η ^ 4 / 2) p X) (G := fun X => Core p X ∧ AtypRow 4 (η ^ 4 / 2) p a X) (fun X rX h => by
      by_cases b3 : BadRows 3 (η ^ 4 / 2) p X
      · exact Or.inl ⟨h.1, b3⟩
      by_cases b4 : AtypRow 4 (η ^ 4 / 2) p a X
      · exact Or.inr ⟨h.1, b4⟩
      obtain ⟨core, ρ, Y, rY, off, ker, no⟩ := h
      exact absurd (permuted hη p1 p2 g1 (by omega) ha rX rY core b3 b4 ρ off ker) no)
  obtain ⟨K, hK⟩ : ∃ x, x = -(n * Real.binEntropy p) := ⟨_, rfl⟩
  rw [← hK] at b1 b2 ⊢
  have w1 : Real.exp (K - c₁ * n) ≤ Real.exp (K - c * n) := by gcongr; rw [hc']; exact min_le_left _ _
  have w2 : Real.exp (K - c₂ * n) ≤ Real.exp (K - c * n) := by gcongr; rw [hc']; exact min_le_right _ _
  have two : (2 : ℝ) ≤ Real.exp (c / 2 * n) := by
    have : (⌈2 / c⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈2 / c⌉₊ ≤ n)
    have := (Nat.le_ceil (2 / c)).trans this
    rw [div_le_iff₀ c0] at this
    linarith [Real.add_one_le_exp (c / 2 * n)]
  calc prob n a (fun X => Core p X ∧ Other a X) ≤ 2 * Real.exp (K - c * n) := by linarith [show prob n a (fun X => Core p X ∧ Other a X) ≤ _ from un, b1, b2]
    _ ≤ Real.exp (c / 2 * n) * Real.exp (K - c * n) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end SquaresCt
