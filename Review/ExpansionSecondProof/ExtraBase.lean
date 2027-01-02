module

public import Review.ExpansionSecondProof.TwoTerms

@[expose] public section

/-! # Successful signed triples -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset Function Matrix Filter Topology
open scoped Classical
open FiniteMath.Verification.ExpansionSwitch (mass weight exchange)

variable {m n r : ℕ}

theorem mass_marginal_le' {R : Type} [Fintype R] {k : ℕ} {l : R → ℝ} (hl : Law l) (e : Fin k ↪ Fin m)
    (E : (Fin k → R) → Prop) :
    mass (weight fun _ : Fin m => l) (fun y => E fun i => y (e i)) ≤
      mass (weight fun _ : Fin k => l) E := by
  refine mass_block (fun _ => hl) (univ.map e) _ fun y => ?_
  let f : Fin k ≃ {i // i ∈ univ.map e} :=
    Equiv.ofBijective (fun i => ⟨e i, Finset.mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩) ⟨
      fun a b hab => e.injective (congrArg Subtype.val hab), fun ⟨i, hi⟩ => by
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hi
        exact ⟨a, Subtype.ext ha⟩⟩
  rw [← mass_reindex f]
  refine le_of_eq (mass_congr fun x => ?_)
  have : (fun i => (fun i => if hi : i ∈ univ.map e then (x ∘ f.symm) ⟨i, hi⟩ else y ⟨i, hi⟩) (e i)) = x := by
    funext i
    have hi : e i ∈ univ.map e := Finset.mem_map.mpr ⟨i, mem_univ _, rfl⟩
    dsimp only
    rw [dite_eq_left hi]
    exact congrArg x (f.symm_apply_apply i)
  rw [this]

/-- An event on some of the rows. -/
theorem mass_marginal' {R : Type} [Fintype R] {k : ℕ} {l : R → ℝ} (hl : Law l) (e : Fin k ↪ Fin m)
    (E : (Fin k → R) → Prop) :
    mass (weight fun _ : Fin m => l) (fun y => E fun i => y (e i)) =
      mass (weight fun _ : Fin k => l) E := by
  refine le_antisymm (mass_marginal_le' hl e E) ?_
  have h := mass_marginal_le' hl e fun x => ¬ E x
  rw [mass_not (Law.weight fun _ => hl), mass_not (Law.weight fun _ => hl)] at h
  linarith

/-- A lower bound for a test on a fresh coordinate. -/
theorem mass_fresh_ge {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] {w : ι → R → ℝ}
    (hw : ∀ i, Law (w i)) (i : ι) (G : (ι → R) → Prop) (T : (ι → R) → R → Prop)
    (hG : ∀ A y, G (update A i y) ↔ G A) (hT : ∀ A y, T (update A i y) = T A) {c : ℝ}
    (h : ∀ A, G A → c ≤ mass (w i) (T A)) :
    c * mass (weight w) G ≤ mass (weight w) (fun A => G A ∧ T A (A i)) := by
  have h₁ := mass_fresh hw i G (fun A y => ¬ T A y) hG (fun A y => by rw [hT]) (c := 1 - c)
    fun A hA => by rw [mass_not (hw i)]; linarith [h A hA]
  have h₂ := mass_split (p := weight w) G fun A => T A (A i)
  linarith

/-- If at most one word is allowed, its mass bounds the event. -/
theorem mass_unique {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {c : ℝ} (hc : ∀ x, p x ≤ c) (hc₀ : 0 ≤ c)
    (E : Ω → Prop) (h : ∀ a b, E a → E b → a = b) : mass p E ≤ c := by
  by_cases hex : ∃ a, E a
  · obtain ⟨a₀, h₀⟩ := hex
    refine le_trans (le_of_eq ?_) (hc a₀)
    unfold mass
    exact (sum_eq_single a₀ (fun a _ ha => ite_eq_right fun h' => ha (h a a₀ h' h₀))
      fun h' => absurd (mem_univ _) h').trans (ite_eq_left h₀)
  · refine le_trans (le_of_eq ?_) hc₀
    exact sum_eq_zero fun a _ => ite_eq_right fun h' => hex ⟨a, h'⟩

theorem weight_word_le {l : Fin 3 → ℝ} (hl : Law l) {c : ℝ} (hc : ∀ a, l a ≤ c) (y : Fin n → Fin 3) :
    weight (fun _ : Fin n => l) y ≤ c^n := by
  unfold weight
  refine (prod_le_prod₀ (fun i _ => hl.nonneg _) fun i _ => hc (y i)).trans_eq ?_
  simp

/-! ## Signed sums of k letters -/

theorem mass_sv_pred {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) {S T : Finset (Fin m)} (hT : T ⊆ S)
    (P : ℤ → Prop) :
    mass (weight fun _ : Fin m => entry3 ρ δ) (fun y => P (dot3 (sv S T) y)) =
      mass (weight fun _ : Fin S.card => entry3 ρ δ)
        (fun x => P (∑ i : Fin S.card, (if (i:ℕ) < T.card then -1 else 1) * letter3 (x i))) := by
  obtain ⟨e, he, heT⟩ := exists_labels hT
  rw [← mass_marginal hl e]
  refine mass_congr fun y => ?_
  have : dot3 (sv S T) y =
      ∑ i : Fin S.card, (if (i:ℕ) < T.card then -1 else 1) * letter3 (y (e i)) := by
    unfold dot3
    rw [← sum_subset (subset_univ S) fun j _ hj => by rw [sv, ite_eq_right hj, zero_mul]]
    have hsum : ∑ j ∈ S, sv S T j * letter3 (y j) = ∑ j ∈ univ.map e, sv S T j * letter3 (y j) := by
      rw [he]
    rw [hsum, sum_map]
    refine sum_congr rfl fun i _ => ?_
    have h₁ : e i ∈ S := by
      have : e i ∈ univ.map e := Finset.mem_map.mpr ⟨i, mem_univ _, rfl⟩
      rwa [he] at this
    rw [sv, ite_eq_left h₁]
    by_cases h : e i ∈ T
    · rw [ite_eq_left h, ite_eq_left ((heT i).mp h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((heT i).mpr h')]
  rw [this]

/-- The probability that a signed sum of three copies, j with a minus sign, is 1 or −1. -/
def tk (ρ δ : ℝ) (j : ℕ) : ℝ := mass (weight fun _ : Fin 3 => entry3 ρ δ)
  (fun x => |∑ i : Fin 3, (if (i:ℕ) < j then -1 else 1) * letter3 (x i)| = 1)

theorem tk_symm (ρ δ : ℝ) : tk ρ δ 2 = tk ρ δ 1 := by
  unfold tk
  rw [← mass_reindex (Fin.revPerm : Fin 3 ≃ Fin 3)]
  refine mass_congr fun x => ?_
  have : ∑ i : Fin 3, (if (i:ℕ) < 2 then -1 else 1) * letter3 ((x ∘ Fin.revPerm.symm) i) =
      -∑ i : Fin 3, (if (i:ℕ) < 1 then -1 else 1) * letter3 (x i) := by
    rw [← Equiv.sum_comp (Fin.revPerm : Fin 3 ≃ Fin 3), ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h₁ : (x ∘ Fin.revPerm.symm) (Fin.revPerm i) = x i := congrArg x (Equiv.symm_apply_apply _ _)
    rw [h₁]
    have h₂ : ((Fin.revPerm i : Fin 3) : ℕ) = 3 - (i+1) := by simp [Fin.val_rev]
    rw [h₂]
    have := i.2
    by_cases h : (i:ℕ) < 1
    · rw [ite_eq_left h, ite_eq_right (by omega)]; ring
    · rw [ite_eq_right h, ite_eq_left (by omega)]; ring
  rw [this, abs_neg]

/-- The combination of the rows with coefficients z is a sign vector. -/
def Suc (z : Fin r → ℤ) (A : Fin r → Fin n → Fin 3) : Prop := ∀ j, |dot3 z (flip3 A j)| = 1

theorem mass_columns {l : Fin 3 → ℝ} (P : (Fin r → Fin 3) → Prop) :
    mass (weight fun _ : Fin r => weight fun _ : Fin n => l) (fun A => ∀ j, P (flip3 A j)) =
      mass (weight fun _ : Fin r => l) P ^ n := by
  have h₁ := mass_flip3 (m := n) (n := r) l (fun X => ∀ j, P (X j))
  refine h₁.trans ?_
  refine (mass_forall (fun _ : Fin n => weight fun _ : Fin r => l) fun _ => P).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]

theorem mass_suc {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) {q : Lab r} (hq : q ∈ Q r 3) :
    mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ) (Suc (lv q)) =
      tk ρ δ q.2.card ^ n := by
  refine (mass_columns fun y => |dot3 (lv q) y| = 1).trans ?_
  congr 1
  unfold lv
  rw [mass_sv_pred hl (Q_sub hq) fun t => |t| = 1]
  have h3 : q.1.card = 3 := (mem_Q.mp hq).1
  unfold tk
  rw [h3]

/-- The expected number of successes. -/
def tripleMean (ρ δ : ℝ) (r n : ℕ) : ℝ := r.choose 3 * (tk ρ δ 0 ^ n + 3 * tk ρ δ 1 ^ n)

theorem sum_suc {ρ δ : ℝ} (hl : Law (entry3 ρ δ)) (r n : ℕ) :
    ∑ q ∈ Q r 3, mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ) (Suc (lv q)) =
      tripleMean ρ δ r n := by
  rw [sum_congr rfl fun q hq => mass_suc hl hq, sum_Q (by norm_num) fun j => tk ρ δ j ^ n]
  unfold tripleMean
  simp only [sum_range_succ, sum_range_zero, tk_symm]
  norm_num [Nat.choose]
  left; ring

theorem card_Q3_le (r : ℕ) : ((Q r 3).card : ℝ) ≤ 4 * (r:ℝ)^3 := by
  have h := sum_Q (m := r) (k := 3) (by norm_num) fun _ => 1
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  norm_num [sum_range_succ, Nat.choose] at h
  rw [h]
  have : (r.choose 3 : ℝ) ≤ (r:ℝ)^3 := by exact_mod_cast Nat.choose_le_pow r 3
  linarith

/-! ## Two triples in one column -/

theorem mass_letter_zero {l : Fin 3 → ℝ} (hl : Law l) {w : ℝ} (hw : l 0 ≤ w) (i : Fin r) :
    mass (weight fun _ : Fin r => l) (fun y => y i = 0) ≤ w := by
  have hw₀ : 0 ≤ w := (hl.nonneg 0).trans hw
  have := mass_fresh (fun _ : Fin r => hl) i (fun _ => True) (fun _ a => a = 0)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) (c := w) fun _ _ => by
      refine le_trans (le_of_eq ?_) hw
      unfold mass
      exact (sum_eq_single 0 (fun a _ ha => ite_eq_right ha) fun h => absurd (mem_univ _) h).trans
        (ite_eq_left rfl)
  simp only [true_and] at this
  refine this.trans ?_
  have := mass_le_one (Law.weight fun _ : Fin r => hl) fun _ => True
  nlinarith

/-- One success has probability near 3/4. -/
theorem one_suc_le {ρ δ w : ℝ} (hW : Win w ρ δ) (hw : w ≤ 1/1000) {q : Lab r} (hq : q ∈ Q r 3) :
    mass (weight fun _ : Fin r => entry3 ρ δ) (fun y => |dot3 (lv q) y| = 1) ≤ 0.76 := by
  have hl := hW.law (by linarith)
  have hw₀ : 0 ≤ w := hW.1.trans hW.2.1
  unfold lv
  rw [mass_sv_pred hl (Q_sub hq) fun t => |t| = 1]
  have h3 : q.1.card = 3 := (mem_Q.mp hq).1
  have hT : q.2.card ≤ 3 := h3 ▸ card_le_card (Q_sub hq)
  rw [h3]
  generalize q.2.card = j at hT
  refine (mass_word_le (K := 6) (w := w) hl hW.2.1 (hW.letter_le (by linarith)) _ fun s hs => ?_).trans ?_
  · have hsub : s ⊆ univ.filter fun b : Fin 3 → Bool =>
        |∑ i : Fin 3, (if (i:ℕ) < j then -1 else 1) * bv (b i)| = 1 := by
      intro b hb
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have := hs b hb
      simpa only [letter3_sg] using this
    refine (card_le_card hsub).trans ?_
    clear hsub hs
    interval_cases j <;> decide
  · have h₁ : (1/2+w)^3 ≤ (0.501:ℝ)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    push_cast
    norm_num at h₁ ⊢
    linarith

/-- Triples on different supports. -/
theorem two_suc_off {ρ δ w : ℝ} (hW : Win w ρ δ) (hw : w ≤ 1/1000) {q q' : Lab r} (hq : q ∈ Q r 3)
    (hq' : q' ∈ Q r 3) (hne : q.1 ≠ q'.1) :
    mass (weight fun _ : Fin r => entry3 ρ δ)
      (fun y => |dot3 (lv q) y| = 1 ∧ |dot3 (lv q') y| = 1) ≤ 0.65 := by
  have hl := hW.law (by linarith)
  have hw₀ : 0 ≤ w := hW.1.trans hW.2.1
  have hc (a) : entry3 ρ δ a ≤ 0.501 := (hW.letter_le (by linarith) a).trans (by linarith)
  have hlaw := Law.weight (ι := Fin r) fun _ => hl
  have h3 := (mem_Q.mp hq).1
  have h3' := (mem_Q.mp hq').1
  obtain ⟨i, hi, hi'⟩ : ∃ i ∈ q.1, i ∉ q'.1 := by
    by_contra! h
    exact hne (eq_of_subset_of_card_le h (by rw [h3, h3']))
  obtain ⟨k, hk, hki⟩ : ∃ k ∈ q.1, k ≠ i := exists_mem_ne (by omega) i
  set z := lv q with hz
  set z' := lv q' with hz'
  have hzi : z i ≠ 0 := lv_ne.mpr hi
  have hzk : z k ≠ 0 := lv_ne.mpr hk
  have hzi' : z' i = 0 := by by_contra h; exact hi' (lv_ne.mp h)
  let u := update z i 0
  have hu : u ≠ 0 := fun h0 => hzk (by
    have := congrFun h0 k
    simpa [u, update_of_ne hki] using this)
  have hui : u i = 0 := update_self _ _ _
  have hdot (y : Fin r → Fin 3) : dot3 z y = dot3 u y + z i * letter3 (y i) := by
    unfold dot3
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => u j * letter3 (y j)) (mem_univ i)]
    rw [hui, zero_mul, zero_add, add_comm]
    congr 1
    exact sum_congr rfl fun j hj => by simp only [u]; rw [update_of_ne (ne_of_mem_erase hj)]
  have hfix (y : Fin r → Fin 3) (a : Fin 3) : dot3 u (update y i a) = dot3 u y := by
    rw [dot3_update, hui, zero_mul, add_zero]
  have hfix' (y : Fin r → Fin 3) (a : Fin 3) : dot3 z' (update y i a) = dot3 z' y := by
    rw [dot3_update, hzi', zero_mul, add_zero]
  have hz1 : |z i| = 1 := by
    simp only [hz, lv, sv]
    rw [ite_eq_left hi]
    split <;> norm_num
  have h₁ := mass_fresh (fun _ : Fin r => hl) i (fun y => |dot3 z' y| = 1 ∧ ¬ dot3 u y = 0)
    (fun y a => |dot3 u y + z i * letter3 a| = 1) (fun y a => by rw [hfix, hfix'])
    (fun y a => by rw [hfix]) (c := 0.501) fun y hy => mass_single hc (by norm_num) _ fun a b ha hb => by
      obtain ⟨_, h0⟩ := hy
      generalize dot3 u y = t at h0 ha hb
      rcases (abs_eq (by norm_num)).mp hz1 with h | h <;> rw [h] at ha hb <;>
        rw [abs_eq (by norm_num)] at ha hb <;> revert ha hb <;>
        fin_cases a <;> fin_cases b <;> simp [letter3] <;> omega
  have h₂ := mass_split (p := weight fun _ : Fin r => entry3 ρ δ)
    (fun y => |dot3 z' y| = 1) (fun y => dot3 u y = 0)
  have h₃ := one_suc_le hW hw hq'
  have h₄ := mass_dot3_le hl hc (by norm_num) u hu 0
  have h₅ : mass (weight fun _ : Fin r => entry3 ρ δ) (fun y => |dot3 z' y| = 1 ∧ dot3 u y = 0) ≤ 0.501 :=
    (mass_mono hlaw.nonneg fun y hy => hy.2).trans h₄
  have h₆ : mass (weight fun _ : Fin r => entry3 ρ δ) (fun y => |dot3 z y| = 1 ∧ |dot3 z' y| = 1) ≤
      mass (weight fun _ : Fin r => entry3 ρ δ) (fun y => |dot3 z' y| = 1 ∧ dot3 u y = 0) +
      mass (weight fun _ : Fin r => entry3 ρ δ) (fun y => (|dot3 z' y| = 1 ∧ ¬ dot3 u y = 0) ∧
        |dot3 u y + z i * letter3 (y i)| = 1) := by
    refine (mass_mono hlaw.nonneg fun y hy => ?_).trans (mass_or_le hlaw.nonneg _ _)
    by_cases h : dot3 u y = 0
    · exact Or.inl ⟨hy.2, h⟩
    · exact Or.inr ⟨⟨hy.2, h⟩, by rw [← hdot]; exact hy.1⟩
  norm_num at h₁ h₃ h₅ ⊢
  linarith

/-- Triples on one support. -/
theorem two_suc_on {ρ δ w : ℝ} (hW : Win w ρ δ) (hw : w ≤ 1/1000) {q q' : Lab r} (hq : q ∈ Q r 3)
    (hq' : q' ∈ Q r 3) (he : q.1 = q'.1) (hne : q ≠ q') :
    mass (weight fun _ : Fin r => entry3 ρ δ)
      (fun y => |dot3 (lv q) y| = 1 ∧ |dot3 (lv q') y| = 1) ≤ 0.65 := by
  have hl := hW.law (by linarith)
  have hw₀ : 0 ≤ w := hW.1.trans hW.2.1
  have hc (a) : entry3 ρ δ a ≤ 0.501 := (hW.letter_le (by linarith) a).trans (by linarith)
  have hlaw := Law.weight (ι := Fin r) fun _ => hl
  obtain ⟨j, hj, hj1, _⟩ := first_mem (by norm_num) hq
  have hj1' : lv q' j = 1 := by
    obtain ⟨j', h₁, h₂, h₃⟩ := first_mem (by norm_num) hq'
    obtain ⟨j₂, g₁, g₂, g₃⟩ := first_mem (by norm_num) hq
    have : j₂ = j' := le_antisymm (g₃ j' (he ▸ h₁)) (h₃ j₂ (he ▸ g₁))
    obtain ⟨a, b, c⟩ := first_mem (by norm_num) hq
    have hj2 : ∀ i ∈ q.1, j ≤ i := by assumption
    have : j = j' := le_antisymm (hj2 j' (he ▸ h₁)) (h₃ j (he ▸ hj))
    rw [this]; exact h₂
  -- agreement and disagreement
  let a (i : Fin r) : ℤ := if lv q i = lv q' i then lv q i else 0
  let b (i : Fin r) : ℤ := if lv q i = lv q' i then 0 else lv q i
  have hval (q : Lab r) (i) (hi : i ∈ q.1) : lv q i = 1 ∨ lv q i = -1 := by
    simp only [lv, sv]; rw [ite_eq_left hi]; split <;> simp
  have hz0 (q : Lab r) (i) (hi : i ∉ q.1) : lv q i = 0 := by
    by_contra h; exact hi (lv_ne.mp h)
  have hs₁ (i) : lv q i = a i + b i := by
    simp only [a, b]; split <;> ring
  have hs₂ (i) : lv q' i = a i - b i := by
    simp only [a, b]
    split
    · next h => rw [← h]; ring
    · next h =>
      by_cases hi : i ∈ q.1
      · rcases hval q i hi with h₁ | h₁ <;> rcases hval q' i (he ▸ hi) with h₂ | h₂ <;>
          rw [h₁, h₂] at h ⊢ <;> simp at h ⊢
      · rw [hz0 q i hi, hz0 q' i (he ▸ hi)]; ring
  have hd₁ (y : Fin r → Fin 3) : dot3 (lv q) y = dot3 a y + dot3 b y := by
    unfold dot3; rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [hs₁]; ring
  have hd₂ (y : Fin r → Fin 3) : dot3 (lv q') y = dot3 a y - dot3 b y := by
    unfold dot3; rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [hs₂]; ring
  have ha : a ≠ 0 := by
    intro h0
    have := congrFun h0 j
    simp only [a, hj1, hj1', ite_true, Pi.zero_apply] at this
    exact one_ne_zero this
  have hb : b ≠ 0 := by
    intro h0
    refine hne (lv_eq (by norm_num) (by norm_num) hq hq' (j := j) (by rw [hj1]; norm_num) fun i => ?_)
    have := congrFun h0 i
    rw [hj1, hj1', hs₁, hs₂, this]; simp
  have hcard : sz a + sz b = 3 := by
    rw [← sz_lv hq]
    unfold sz
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, a, b]
      by_cases h : lv q i = lv q' i <;> simp [h]
    · rw [disjoint_left]
      intro i h₁ h₂
      have h₁ := (mem_filter.mp h₁).2
      have h₂ := (mem_filter.mp h₂).2
      simp only [a, b] at h₁ h₂
      by_cases h : lv q i = lv q' i <;> simp [h] at h₁ h₂
  have hpos (z : Fin r → ℤ) (hz : z ≠ 0) : 0 < sz z := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hone (z : Fin r → ℤ) (hz : sz z = 1) :
      mass (weight fun _ : Fin r => entry3 ρ δ) (fun y => dot3 z y = 0) ≤ 0.001 := by
    obtain ⟨i, hi⟩ := card_eq_one.mp hz
    have hzi : z i ≠ 0 := by
      have : i ∈ univ.filter fun j => z j ≠ 0 := by rw [hi]; exact mem_singleton_self i
      exact (mem_filter.mp this).2
    refine (mass_mono hlaw.nonneg fun y hy => ?_).trans
      ((mass_letter_zero hl hW.2.1 i).trans (by linarith))
    have h₁ : dot3 z y = z i * letter3 (y i) := by
      unfold dot3
      refine sum_eq_single i (fun j _ hj => ?_) fun h => absurd (mem_univ _) h
      have : z j = 0 := by
        by_contra h
        have : j ∈ univ.filter fun j => z j ≠ 0 := mem_filter.mpr ⟨mem_univ _, h⟩
        rw [hi, mem_singleton] at this
        exact hj this
      rw [this, zero_mul]
    rw [h₁] at hy
    exact letter3_injective ((mul_eq_zero.mp hy).resolve_left hzi)
  have hmain : mass (weight fun _ : Fin r => entry3 ρ δ)
      (fun y => |dot3 (lv q) y| = 1 ∧ |dot3 (lv q') y| = 1) ≤
      mass (weight fun _ : Fin r => entry3 ρ δ) (fun y => dot3 a y = 0) +
        mass (weight fun _ : Fin r => entry3 ρ δ) (fun y => dot3 b y = 0) := by
    refine (mass_mono hlaw.nonneg fun y hy => ?_).trans (mass_or_le hlaw.nonneg _ _)
    obtain ⟨h₁, h₂⟩ := hy
    rw [hd₁, abs_eq (by norm_num)] at h₁
    rw [hd₂, abs_eq (by norm_num)] at h₂
    omega
  have g₁ := mass_dot3_le hl hc (by norm_num) a ha 0
  have g₂ := mass_dot3_le hl hc (by norm_num) b hb 0
  have p₁ := hpos a ha
  have p₂ := hpos b hb
  rcases (by omega : sz a = 1 ∨ sz b = 1) with h | h
  · have := hone a h
    norm_num at g₂ this ⊢; linarith
  · have := hone b h
    norm_num at g₁ this ⊢; linarith

theorem two_suc {ρ δ w : ℝ} (hW : Win w ρ δ) (hw : w ≤ 1/1000) {q q' : Lab r} (hq : q ∈ Q r 3)
    (hq' : q' ∈ Q r 3) (hne : q ≠ q') :
    mass (weight fun _ : Fin r => weight fun _ : Fin n => entry3 ρ δ)
      (fun A => Suc (lv q) A ∧ Suc (lv q') A) ≤ 0.65^n := by
  have h := mass_columns (r := r) (n := n) (l := entry3 ρ δ)
    fun y => |dot3 (lv q) y| = 1 ∧ |dot3 (lv q') y| = 1
  refine (le_of_eq (Eq.trans (mass_congr fun A => ?_) h)).trans ?_
  · exact forall_and.symm
  · refine pow_le_pow_left₀ (mass_nonneg (Law.weight fun _ => hW.law (by linarith)).nonneg _) ?_ n
    by_cases he : q.1 = q'.1
    · exact two_suc_on hW hw hq hq' he hne
    · exact two_suc_off hW hw hq hq' he

end FiniteMath.SecondTerm
end
