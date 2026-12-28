module

public import Review.LawMoreProof.Limits

@[expose] public section

/-! Blocks of `k+1` equal rows alone give half of their first moment, for every law with two letters. So zero
lines have a vanishing share as soon as their base is not larger. -/

noncomputable section
namespace FiniteMath.LawExamples
open Finset Filter Matrix JSS.Multiplicity
open scoped Classical Topology

variable {k : ℕ} {ι : Type} [Fintype ι] {a : ι → ℂ} {w : ι → ℝ}

/-- The letters can be placed at nonzero residues modulo a prime. -/
theorem residues (ι : Type) [Fintype ι] :
    ∃ (q : ℕ) (_ : Fact q.Prime) (b : ι → ZMod q), Function.Injective b ∧ ∀ x, b x ≠ 0 := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (Fintype.card ι + 2)
  have : Fact q.Prime := ⟨hp⟩
  have hlt (x : ι) : (Fintype.equivFin ι x : ℕ) + 1 < q := by have := (Fintype.equivFin ι x).2; omega
  refine ⟨q, this, fun x => (((Fintype.equivFin ι x : ℕ) + 1 : ℕ) : ZMod q), fun x y h => ?_, fun x h => ?_⟩
  · have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rw [Nat.mod_eq_of_lt (hlt x), Nat.mod_eq_of_lt (hlt y)] at h'
    exact (Fintype.equivFin ι).injective (Fin.ext (by omega))
  · rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (Nat.succ_pos _) h) (not_le.2 (hlt x))

theorem atom_lt_one [Nontrivial ι] (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (x : ι) : w x < 1 := by
  obtain ⟨y, hy⟩ := exists_ne x
  have h := add_le_sum (fun i _ => (hw i).le) (mem_univ x) (mem_univ y) hy.symm
  rw [hs] at h
  linarith [hw y]

theorem coll_drop [Nontrivial ι] (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (k : ℕ) :
    coll w (k + 1) < coll w k :=
  sum_lt_sum_of_nonempty univ_nonempty fun x _ => by
    rw [pow_succ (w x) (k + 1)]
    exact mul_lt_of_lt_one_right (pow_pos (hw x) _) (atom_lt_one hw hs x)

theorem tail_blocks [Nontrivial ι] (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hk : 0 < k) (n : ℕ) :
    n.choose (k + 1) * coll w k ^ n - (n.choose (k + 1) : ℝ) ^ 2 * coll w (k + 1) ^ n ≤
      prob (n := n) a w (atLeast k) := by
  obtain ⟨q, hq, b, hb, hb0⟩ := residues ι
  let G : Finset (ZMod q) := {1}
  have hG0 : (0 : ZMod q) ∉ G := by simp [G]
  have hG : ∀ t ∈ G, JSS.Multipliers.IsLawMultiplier w b t := fun t ht => by
    rw [mem_singleton.1 ht]
    exact one_isLawMultiplier w b
  let P (S : PropSupport n k) : PropLabel G n k := ⟨S, fun _ => ⟨1, mem_singleton_self 1⟩⟩
  have hP (S : PropSupport n k) (i : Fin n) : propMultiplier (P S) i = 1 := by
    unfold propMultiplier
    split_ifs <;> rfl
  let E (S : PropSupport n k) (X : Matrix (Fin n) (Fin n) ι) : Prop := rowEvent (.inr (P S)) (X.map b)
  have hE (S : PropSupport n k) (X : Matrix (Fin n) (Fin n) ι) (h : E S X) (i : Fin n) (hi : i ∈ S.1)
      (j : Fin n) : X i j = X (anchor S) j := by
    have h1 := h j i hi
    rw [hP, one_mul] at h1
    exact hb h1
  have hzero : (∑ x, if b x = 0 then w x else 0) = 0 := sum_eq_zero fun x _ => ite_eq_right (hb0 x)
  have hpair : ∀ S T, S ≠ T → eventMass (JSS.Sparse.weight w) (fun X : Matrix (Fin n) (Fin n) ι =>
      E S X ∧ E T X) ≤ coll w (k + 1) ^ n := by
    intro S T hST
    have hne : rowSpace (.inr (P S) : RowLabel G n k) ≠ rowSpace (.inr (P T)) := fun h => by
      have h1 := rowSpace_injective hG0 hk h
      exact hST (congrArg Sigma.fst (Sum.inr_injective h1))
    set U := rowSpace (.inr (P S) : RowLabel G n k)
    set V := rowSpace (.inr (P T) : RowLabel G n k)
    have he : (fun X : Matrix (Fin n) (Fin n) ι => E S X ∧ E T X) =
        fun X => ∀ j, (fun i => b (X.col j i)) ∈ U ⊓ V := by
      funext X
      exact propext forall_and.symm
    have hcod := JSS.Extremizer.inf_codim_succ U V (rowSpace_codim _) (rowSpace_codim _) hne
    have hdim := (U ⊓ V).finrank_quotient_add_finrank
    rw [Module.finrank_pi] at hdim
    have hc0 : 0 ≤ coll w (k + 1) := (coll_pos hw _).le
    have hroot : (coll w (k + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) ^ (k + 1) = coll w (k + 1) :=
      Real.rpow_inv_natCast_pow hc0 (Nat.succ_ne_zero k)
    have hbound := JSS.sparse_subspace_le (w := w) (a := b) (k := k + 1) (d := k + 1)
      (β := coll w (k + 1) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) hw hs hb (Nat.succ_pos k) (Real.rpow_nonneg hc0 _)
      hroot.ge (by rw [hzero]; exact Real.rpow_nonneg hc0 _) (U ⊓ V) (by omega) le_rfl
    rw [hroot] at hbound
    change JSS.Sparse.mass w _ ≤ _
    rw [he]
    refine (JSS.Sparse.mass_columns (w := w) (n := n) fun x : Fin n → ι => (fun i => b (x i)) ∈ U ⊓ V).trans_le ?_
    exact pow_le_pow_left₀ (sum_nonneg fun x _ => by
      split_ifs; exacts [prod_nonneg fun _ _ => (hw _).le, le_rfl]) hbound n
  have hbon := (finite_union_bonferroni (JSS.Sparse.weight w) (fun X => weight_nonneg hw X) E
    (pow_nonneg (coll_pos hw (k + 1)).le n) hpair).1
  have hsum : ∑ S, eventMass (JSS.Sparse.weight w) (E S) = n.choose (k + 1) * coll w k ^ n := by
    have h (S : PropSupport n k) : eventMass (JSS.Sparse.weight w) (E S) = coll w k ^ n :=
      JSS.Shannon.Counting.propLabel_mass hw hs hb hG (P S)
    rw [sum_congr rfl fun S _ => h S, sum_const, card_univ, card_propSupport, nsmul_eq_mul]
  rw [hsum, card_propSupport] at hbon
  refine hbon.trans (sum_le_sum fun X _ => ?_)
  by_cases h : ∃ S, E S X
  · obtain ⟨S, hS⟩ := h
    have hrank : atLeast k (X.map a) := by
      refine proportionalRows_rank (G := {1}) ⟨S.1, S.2, anchor S, anchor_mem S, fun _ => 1, rfl,
        fun _ _ => ⟨one_ne_zero, rfl⟩, fun i hi j => ?_⟩
      rw [one_mul, map_apply, map_apply, hE S X hS i hi j]
    rw [ite_eq_left ⟨S, hS⟩, ite_eq_left hrank]
    rfl
  · rw [ite_eq_right h]
    split_ifs
    · exact weight_nonneg hw X
    · exact le_rfl

theorem tail_half [Nontrivial ι] (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, 1 / 2 * (n.choose (k + 1) * coll w k ^ n) ≤ prob (n := n) a w (atLeast k) := by
  have hc := coll_pos hw k
  have hc' := coll_pos hw (k + 1)
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one (k + 1) (r := coll w (k + 1) / coll w k)
    (by rw [abs_of_pos (by positivity), div_lt_one hc]; exact coll_drop hw hs k)
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  refine le_trans ?_ (tail_blocks (a := a) hw hs hk n)
  have h1 : (n.choose (k + 1) : ℝ) ≤ (n : ℝ) ^ (k + 1) := by exact_mod_cast Nat.choose_le_pow n (k + 1)
  have h2 : (n.choose (k + 1) : ℝ) * coll w (k + 1) ^ n ≤ 1 / 2 * coll w k ^ n := by
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hn
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hn.le
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (n.choose (k + 1)))
  nlinarith [h3]

/-! ## Shares -/

variable [Nontrivial ι]

theorem tail_pos (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, 0 < prob (n := n) a w (atLeast k) := by
  filter_upwards [tail_half (a := a) hw hs hk, eventually_gt_atTop k] with n hn hnk
  have h0 : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hnk
  have := coll_pos hw k
  exact lt_of_lt_of_le (by positivity) hn

omit [Nontrivial ι] in
theorem prob_and (hw : ∀ x, 0 < w x) (n : ℕ) (E E' : Matrix (Fin n) (Fin n) ℂ → Prop) :
    prob a w (fun M => E M ∧ E' M) ≤ prob a w E' ∧ prob a w (fun M => E M ∧ E' M) ≤ prob a w E ∧
      0 ≤ prob a w (fun M => E M ∧ E' M) :=
  ⟨prob_mono hw fun _ h => h.2, prob_mono hw fun _ h => h.1, sum_nonneg fun X _ => by
    split_ifs; exacts [weight_nonneg hw X, le_rfl]⟩

theorem zero_share_zero (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hk : 0 < k)
    (h : zmass a w ^ k ≤ coll w k) : Tendsto (zeroShare a w k) atTop (𝓝 0) := by
  have hc := coll_pos hw k
  have hz := zmass_nonneg a hw
  have hlim := (small_before (pow_nonneg hz k) h hc k).const_mul 4
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun n => div_nonneg (prob_and hw n _ _).2.2 (sum_nonneg fun X _ => by
      split_ifs; exacts [weight_nonneg hw X, le_rfl])
  · filter_upwards [tail_half (a := a) hw hs hk, tail_pos (a := a) hw hs hk, eventually_gt_atTop k]
      with n h1 h2 hn
    have h0 : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hn
    unfold zeroShare
    rw [div_le_iff₀ h2]
    calc _ ≤ _ := (prob_and hw n _ _).1
      _ ≤ _ := prob_zero_le hw hs k n
      _ = 4 * ((n.choose k : ℝ) * (zmass a w ^ k) ^ n / (n.choose (k + 1) * coll w k ^ n)) *
          (1 / 2 * (n.choose (k + 1) * coll w k ^ n)) := by rw [pow_mul]; field_simp; ring
      _ ≤ _ := by gcongr

abbrev props (w : ι → ℝ) (a : ι → ℂ) (k : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  proportionalRows {t | JSS.Multipliers.IsLawMultiplier w a t} k M ∨
    proportionalRows {t | JSS.Multipliers.IsLawMultiplier w a t} k Mᵀ

theorem prop_share_zero (ha : Function.Injective a) (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1)
    (hn : ∃ x y, w x ≠ w y) (hk : 0 < k) (h : coll w k < zmass a w ^ k) :
    Tendsto (fun n : ℕ => prob (n := n) a w (props w a k) / prob (n := n) a w (atLeast k)) atTop (𝓝 0) := by
  have hc := coll_pos hw k
  have hZ := hc.trans h
  have hlead := (leading_zero ha hw hs hn hk h).1
  have hsmall := (small_after hc.le h k).const_mul ((symmetryCount w a : ℝ) ^ k)
  have hlim := hsmall.div hlead one_ne_zero
  rw [mul_zero, zero_div] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun n => div_nonneg (sum_nonneg fun X _ => by
      split_ifs; exacts [weight_nonneg hw X, le_rfl]) (sum_nonneg fun X _ => by
      split_ifs; exacts [weight_nonneg hw X, le_rfl])
  · filter_upwards [tail_pos (a := a) hw hs hk, eventually_ge_atTop k] with n h2 hn
    have h0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hn
    have hzn : 0 < (zmass a w ^ k) ^ n := by positivity
    have e : (symmetryCount w a : ℝ) ^ k * ((n.choose (k + 1) : ℝ) * coll w k ^ n / (n.choose k * (zmass a w ^ k) ^ n)) /
        (prob (n := n) a w (atLeast k) / (2 * (n.choose k : ℝ) * zmass a w ^ (k * n))) =
        2 * (symmetryCount w a : ℝ) ^ k * n.choose (k + 1) * coll w k ^ n / prob (n := n) a w (atLeast k) := by
      rw [pow_mul]
      field_simp
    rw [Pi.div_apply, e]
    exact div_le_div_of_nonneg_right (prob_prop_le ha (nonzero_letter ha) hw hs k n) h2.le

theorem rest_share (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hk : 0 < k) {B : ℝ} (hB : 0 ≤ B)
    (hBM : B < max (zmass a w ^ k) (coll w k)) :
    Tendsto (fun n : ℕ => B ^ n / prob (n := n) a w (atLeast k)) atTop (𝓝 0) := by
  have hM := hB.trans_lt hBM
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hB hM.le) ((div_lt_one hM).2 hBM)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [tail_pos (a := a) hw hs hk] with n hn using by positivity
  · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have h1 : max (zmass a w ^ k) (coll w k) ^ n ≤ prob (n := n) a w (atLeast k) := by
      rw [prob_tail]
      exact JSS.product_lower_of_weights a w (fun i => (hw i).le) hs k n hn
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1

/-- One mechanism has share one when the other and the rest have share zero. -/
theorem share_one {T X Y R : ℕ → ℝ} (hT : ∀ᶠ n in atTop, 0 < T n) (hX : ∀ᶠ n in atTop, X n ≤ T n)
    (h : ∀ᶠ n in atTop, T n ≤ X n + Y n + R n) (hY : Tendsto (fun n => Y n / T n) atTop (𝓝 0))
    (hR : Tendsto (fun n => R n / T n) atTop (𝓝 0)) : Tendsto (fun n => X n / T n) atTop (𝓝 1) := by
  have hl := (hY.add hR).const_sub 1
  rw [add_zero, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hT, h] with n h1 h2
    rw [← add_div, one_sub_div h1.ne']
    exact div_le_div_of_nonneg_right (by linarith) h1.le
  · filter_upwards [hT, hX] with n h1 h2
    exact (div_le_one h1).2 h2

omit [Nontrivial ι] in
theorem prob_absorb {n : ℕ} {E E' : Matrix (Fin n) (Fin n) ℂ → Prop} (h : ∀ M, E' M → E M) :
    prob a w (fun M => E M ∧ E' M) = prob a w E' := by
  congr 1
  funext M
  exact propext (and_iff_right_of_imp (h M))

theorem zero_rank {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : zeroRows k M ∨ zeroRows k Mᵀ) : atLeast k M := by
  rcases h with h | h
  · exact zeroRows_rank h
  · unfold atLeast
    rw [← rank_transpose]
    exact zeroRows_rank h

omit [Fintype ι] [Nontrivial ι] in
theorem props_rank {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : props w a k M) : atLeast k M := by
  rcases h with h | h
  · exact proportionalRows_rank h
  · unfold atLeast
    rw [← rank_transpose]
    exact proportionalRows_rank h

theorem zero_share_one (ha : Function.Injective a) (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1)
    (hn : ∃ x y, w x ≠ w y) (hk : 0 < k) (h : coll w k < zmass a w ^ k) :
    Tendsto (zeroShare a w k) atTop (𝓝 1) := by
  obtain ⟨T, hT, hTM, hc⟩ := tail_cover ha hw hs hn hk
  unfold zeroShare
  simp only [prob_absorb zero_rank]
  exact share_one (tail_pos hw hs hk) (Eventually.of_forall fun n => prob_mono hw zero_rank) hc
    (prop_share_zero ha hw hs hn hk h) (rest_share hw hs hk hT.le hTM)

theorem prop_share_one (ha : Function.Injective a) (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1)
    (hn : ∃ x y, w x ≠ w y) (hk : 0 < k) (h : zmass a w ^ k < coll w k) :
    Tendsto (fun n : ℕ => prob (n := n) a w (props w a k) / prob (n := n) a w (atLeast k)) atTop (𝓝 1) := by
  obtain ⟨T, hT, hTM, hc⟩ := tail_cover ha hw hs hn hk
  have hz := zero_share_zero (a := a) hw hs hk h.le
  unfold zeroShare at hz
  simp only [prob_absorb zero_rank] at hz
  refine share_one (tail_pos hw hs hk) (Eventually.of_forall fun n => prob_mono hw props_rank) ?_ hz
    (rest_share hw hs hk hT.le hTM)
  filter_upwards [hc] with n h
  linarith

/-! ## The two forms of the symmetries and of proportional lines -/

def mass (a : ι → ℂ) (w : ι → ℝ) (y : ℂ) : ℝ := ∑ x, if a x = y then w x else 0

def symmetries (a : ι → ℂ) (w : ι → ℝ) : Set ℂ := {t | t ≠ 0 ∧ ∀ y, mass a w (t * y) = mass a w y}

omit [Nontrivial ι] in
theorem mass_letter (ha : Function.Injective a) (x : ι) : mass a w (a x) = w x := by
  unfold mass
  rw [sum_eq_single x]
  · simp
  · exact fun y _ hy => ite_eq_right fun h => hy (ha h)
  · simp

omit [Nontrivial ι] in
theorem symmetries_eq (ha : Function.Injective a) (hw : ∀ x, 0 < w x) :
    symmetries a w = {t | JSS.Multipliers.IsLawMultiplier w a t} := by
  ext t
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    have hex (x : ι) : ∃ y, a y = t * a x := by
      by_contra! hn
      have h1 := h (a x)
      rw [mass_letter ha, mass, sum_eq_zero fun y _ => ite_eq_right (hn y)] at h1
      exact (hw x).ne h1
    choose f hf using hex
    have hfi : Function.Injective f := fun x y hxy => by
      have h1 := hf x
      rw [hxy, hf y] at h1
      exact ha (mul_left_cancel₀ ht h1).symm
    refine ⟨Equiv.ofBijective f ⟨hfi, Finite.surjective_of_injective hfi⟩, fun x => ?_, hf⟩
    rw [← mass_letter (w := w) ha, ← mass_letter (w := w) ha x, ← h (a x)]
    exact congrArg _ (hf x)
  · rintro ⟨ht, σ, h1, h2⟩
    refine ⟨ht, fun y => ?_⟩
    unfold mass
    rw [← σ.sum_comp]
    refine sum_congr rfl fun x _ => ?_
    rw [h1, h2]
    simp only [mul_right_inj' ht]

/-- For a group `G` of scalars, choosing one line as the anchor makes no difference. -/
theorem copies_iff {G : Set ℂ} (h0 : (0 : ℂ) ∉ G) (h1 : (1 : ℂ) ∈ G) (hG : ∀ s ∈ G, ∀ t ∈ G, s / t ∈ G) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) : copies G k M ↔ proportionalRows G k M := by
  constructor
  · rintro ⟨S, hS, h⟩
    obtain ⟨r, hr⟩ : S.Nonempty := card_pos.1 (by omega)
    choose! g hg hM using fun i (hi : i ∈ S) => h i hi r hr
    refine ⟨S, hS, r, hr, fun i => if i = r then 1 else g i, ite_eq_left rfl, fun i hi => ?_, fun i hi j => ?_⟩
    · dsimp only
      split_ifs
      · exact ⟨one_ne_zero, h1⟩
      · exact ⟨fun h => h0 (h ▸ hg i hi), hg i hi⟩
    · dsimp only
      split_ifs with hir
      · rw [hir, one_mul]
      · exact hM i hi j
  · rintro ⟨S, hS, r, hr, g, -, hg, hM⟩
    refine ⟨S, hS, fun i hi i' hi' => ⟨g i / g i', hG _ (hg i hi).2 _ (hg i' hi').2, fun j => ?_⟩⟩
    have := (hg i' hi').1
    rw [hM i hi, hM i' hi']
    field_simp

omit [Nontrivial ι] in
theorem copyShare_eq {G : Set ℂ} (h : {t | JSS.Multipliers.IsLawMultiplier w a t} = G) (h0 : (0 : ℂ) ∉ G)
    (h1 : (1 : ℂ) ∈ G) (hG : ∀ s ∈ G, ∀ t ∈ G, s / t ∈ G) (n : ℕ) :
    copyShare G a w k n = prob (n := n) a w (props w a k) / prob (n := n) a w (atLeast k) := by
  unfold copyShare
  rw [← prob_absorb (E := atLeast k) (E' := props w a k) props_rank]
  simp only [copies_iff h0 h1 hG, props, h]

end FiniteMath.LawExamples
