module

public import Review.LawEveryProof.TwoSets
public import Review.LawEveryProof.Base

@[expose] public section

/-!
# Lemma 17.3, two large sets with many compatible pairs

If `y V x` is a letter for more than the fraction `η` of the pairs, by weight, then the product of the probabilities of the two
sets is at most `C₀ p^((1-γ) t)`. The constant does not depend on `t`, on the matrix, or on the sets.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Matrix Filter
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- The probability of one word. -/
def word (w : ι → ℝ) {t : ℕ} (x : Fin t → ι) : ℝ := ∏ i, w (x i)

/-- The probability of a set of words. -/
def weight (w : ι → ℝ) {t : ℕ} (X : Finset (Fin t → ι)) : ℝ := ∑ x ∈ X, word w x

/-- The number `y V x` is a letter. -/
def Compat {F : Type*} [Field F] (b : ι → F) {t : ℕ} (V : Matrix (Fin t) (Fin t) F) (y x : Fin t → ι) : Prop :=
  ∃ s, ((fun i => b (y i)) ᵥ* V) ⬝ᵥ (fun i => b (x i)) = b s

/-- The conditional probability given a set of words. -/
def law (w : ι → ℝ) {t : ℕ} (X : Finset (Fin t → ι)) (x : Fin t → ι) : ℝ := if x ∈ X then word w x / weight w X else 0

omit [Fintype ι] in
theorem word_nonneg (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) {t : ℕ} (x : Fin t → ι) : 0 ≤ word w x :=
  prod_nonneg fun _ _ => hw _

omit [Fintype ι] in
theorem word_pos (w : ι → ℝ) (hw : ∀ s, 0 < w s) {t : ℕ} (x : Fin t → ι) : 0 < word w x := prod_pos fun _ _ => hw _

omit [Fintype ι] in
theorem weight_nonneg (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) {t : ℕ} (X : Finset (Fin t → ι)) : 0 ≤ weight w X :=
  sum_nonneg fun x _ => word_nonneg w hw x

omit [Fintype ι] in
theorem law_nonneg (w : ι → ℝ) (hw : ∀ s, 0 ≤ w s) {t : ℕ} (X : Finset (Fin t → ι)) (x : Fin t → ι) :
    0 ≤ law w X x := by
  unfold law
  split_ifs
  exacts [div_nonneg (word_nonneg w hw x) (weight_nonneg w hw X), le_rfl]

theorem law_sum (w : ι → ℝ) {t : ℕ} (X : Finset (Fin t → ι)) (f : (Fin t → ι) → ℂ) :
    ∑ x, (law w X x : ℂ) * f x = (∑ x ∈ X, (word w x : ℂ) * f x) / (weight w X : ℂ) := by
  rw [sum_div, ← Fintype.sum_ite_mem X]
  refine Fintype.sum_congr _ _ fun x => ?_
  unfold law
  split_ifs
  · push_cast
    ring
  · simp

theorem law_sum_real (w : ι → ℝ) {t : ℕ} (X : Finset (Fin t → ι)) (f : (Fin t → ι) → ℝ) :
    ∑ x, law w X x * f x = (∑ x ∈ X, word w x * f x) / weight w X := by
  rw [sum_div, ← Fintype.sum_ite_mem X]
  refine Fintype.sum_congr _ _ fun x => ?_
  unfold law
  split_ifs
  · ring
  · simp

theorem law_total (w : ι → ℝ) {t : ℕ} (X : Finset (Fin t → ι)) (hX : weight w X ≠ 0) : ∑ x, law w X x = 1 := by
  have h := law_sum_real w X fun _ => 1
  simp only [mul_one] at h
  rw [h]
  exact div_self hX

omit [Fintype ι] in
theorem word_scale (w : ι → ℝ) (p : ℝ) {t : ℕ} (x : Fin t → ι) : word (fun s => w s / p) x = word w x / p ^ t := by
  simp [word, prod_div_distrib]

omit [Fintype ι] in
theorem weight_scale (w : ι → ℝ) (p : ℝ) {t : ℕ} (X : Finset (Fin t → ι)) :
    weight (fun s => w s / p) X = weight w X / p ^ t := by
  simp only [weight, word_scale, sum_div]

omit [Fintype ι] in
theorem law_scale (w : ι → ℝ) (p : ℝ) (hp : p ≠ 0) {t : ℕ} (X : Finset (Fin t → ι)) :
    law (fun s => w s / p) X = law w X := by
  funext x
  simp only [law, word_scale, weight_scale, div_div_div_cancel_right₀ (pow_ne_zero t hp)]

/-- Lemma 17.2 for the conditional law. -/
theorem moment_law_le {q : ℕ} [NeZero q] [Fact q.Prime] (b : ι → ZMod q) (ω : ι → ℝ) (l : ℕ) (α : ℝ) {t : ℕ}
    (X : Finset (Fin t → ι)) (hX : 0 < weight ω X)
    (hR : ∑ ξ : Fin t → ZMod q, ‖∑ x ∈ X, ((∏ i, ω (x i) : ℝ) : ℂ) * ZMod.stdAddChar (∑ i, ξ i * b (x i))‖ ^ (2 * l) ≤
      (q : ℝ) ^ t * (∑ x ∈ X, ∏ i, ω (x i)) ^ (2 * l - α)) :
    moment (law ω X) (fun x i => b (x i)) l ≤ (q : ℝ) ^ t * weight ω X ^ (-α) := by
  have _ : Fact (1 < q) := ⟨(Fact.out : q.Prime).one_lt⟩
  have h1 : moment (law ω X) (fun x i => b (x i)) l = ∑ ξ : Fin t → ZMod q,
      ‖∑ x ∈ X, ((∏ i, ω (x i) : ℝ) : ℂ) * ZMod.stdAddChar (∑ i, ξ i * b (x i))‖ ^ (2 * l) / weight ω X ^ (2 * l) := by
    symm
    refine Fintype.sum_bijective (dotChar ZMod.stdAddChar) (dotChar_bijective _ stdAddChar_ne_zero) _ _ fun ξ => ?_
    rw [law_sum, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hX.le]
    rfl
  rw [h1, ← sum_div, div_le_iff₀ (pow_pos hX _)]
  refine hR.trans_eq ?_
  change _ * weight ω X ^ (2 * (l : ℝ) - α) = _
  rw [mul_assoc, ← Real.rpow_natCast (weight ω X), ← Real.rpow_add hX]
  congr 2
  push_cast
  ring

/-- Solve the two-sided bound for the product `P` of the two weights. -/
theorem solve_bound (Q B ρ α c P : ℝ) (t n : ℕ) (hP : 0 < P) (hB : 0 < B) (hρ : 0 < ρ) (hα : 0 < α)
    (hQ : B ^ (c * α) = Q) (h : ρ ^ n ≤ Q ^ t * P ^ (-α)) : P ≤ ρ ^ (-(n : ℝ) / α) * B ^ (c * t) := by
  rw [Real.rpow_neg hP.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hP α)] at h
  apply (Real.rpow_le_rpow_iff hP.le (by positivity) hα).mp
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hρ.le, ← Real.rpow_mul hB.le,
    div_mul_cancel₀ _ hα.ne', Real.rpow_neg hρ.le, Real.rpow_natCast,
    show c * (t : ℝ) * α = c * α * t by ring, Real.rpow_mul_natCast hB.le, hQ, le_inv_mul_iff₀ (pow_pos hρ n)]
  exact h

/-- The fraction of compatible pairs, as a probability for the conditional laws. -/
theorem compat_fraction {F : Type*} [Field F] (b : ι → F) (w : ι → ℝ) {t : ℕ} (V : Matrix (Fin t) (Fin t) F)
    (X Y : Finset (Fin t → ι)) :
    ∑ z : (Fin t → ι) × (Fin t → ι), (if Compat b V z.1 z.2 then law w Y z.1 * law w X z.2 else 0) =
      (∑ y ∈ Y, ∑ x ∈ X, if Compat b V y x then word w y * word w x else 0) / (weight w Y * weight w X) := by
  have h1 (z : (Fin t → ι) × (Fin t → ι)) : (if Compat b V z.1 z.2 then law w Y z.1 * law w X z.2 else 0) =
      law w Y z.1 * (law w X z.2 * if Compat b V z.1 z.2 then 1 else 0) := by split_ifs <;> ring
  rw [Fintype.sum_congr _ _ h1, Fintype.sum_prod_type]
  simp only [← mul_sum]
  rw [law_sum_real, mul_comm (weight w Y), ← div_div]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [law_sum_real, mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

/-- Lemma 17.3. -/
theorem two_sets [Nontrivial ι] {q : ℕ} [NeZero q] [Fact q.Prime] (b : ι → ZMod q) (hb : Function.Injective b) (w : ι → ℝ)
    (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (γ η : ℝ) (hγ : 0 < γ) (hη : (Fintype.card ι : ℝ) / q < η) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (t : ℕ) (V : Matrix (Fin t) (Fin t) (ZMod q)), IsUnit V.det → ∀ X Y : Finset (Fin t → ι),
      η * weight w X * weight w Y < ∑ y ∈ Y, ∑ x ∈ X, (if Compat b V y x then word w y * word w x else 0) →
      weight w X * weight w Y ≤ C₀ * largest w ^ ((1 - γ) * t) := by
  have hp0 := largest_pos w hw
  have hp1 := largest_lt_one w hw hs
  set p := largest w with hp
  set ω : ι → ℝ := fun s => w s / p with hω
  have hω0 (s) : 0 < ω s := div_pos (hw s) hp0
  have hω1 (s) : ω s ≤ 1 := (div_le_one hp0).2 (le_largest w s)
  have hΩ : ∑ s, ω s = p⁻¹ := by rw [hω, ← sum_div, hs, one_div]
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hB : 1 < p⁻¹ := (one_lt_inv₀ hp0).2 hp1
  have hB0 : 0 < p⁻¹ := inv_pos.2 hp0
  have hlog : 0 < Real.log p⁻¹ := Real.log_pos hB
  set α := Real.log q / Real.log p⁻¹ / (1 + γ) with hαd
  have hα : 0 < α := div_pos (div_pos (Real.log_pos hq) hlog) (by linarith)
  have hQ : p⁻¹ ^ ((1 + γ) * α) = q := by
    rw [hαd, mul_div_cancel₀ _ (by linarith), Real.rpow_def_of_pos hB0, mul_div_cancel₀ _ hlog.ne',
      Real.exp_log (by linarith)]
  have hΩα : (∑ s, ω s) ^ α < q := by
    rw [hΩ, ← hQ]
    exact Real.rpow_lt_rpow_of_exponent_lt hB (lt_mul_of_one_lt_left hα (by linarith))
  obtain ⟨l, hl⟩ := (restriction b hb ω hω0 hω1 α hα hΩα).exists
  set ρ := (η - Fintype.card ι / q) / Fintype.card ι with hρd
  have hρ : 0 < ρ := div_pos (sub_pos.2 hη) hN
  refine ⟨max 1 (ρ ^ (-((4 * l ^ 2 : ℕ) : ℝ) / α)), le_max_left _ _, fun t V hV X Y h => ?_⟩
  have hpos (Z : Finset (Fin t → ι)) (hZ : Z.Nonempty) : 0 < weight w Z := sum_pos (fun x _ => word_pos w hw x) hZ
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [weight] at h
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp [weight] at h
  have hx := hpos X hX
  have hy := hpos Y hY
  have hpt : 0 < p ^ t := pow_pos hp0 t
  have hx' : 0 < weight ω X := by rw [weight_scale]; exact div_pos hx hpt
  have hy' : 0 < weight ω Y := by rw [weight_scale]; exact div_pos hy hpt
  -- a character that sees the bias
  have hw0 (s) : 0 ≤ w s := (hw s).le
  have hbias : (Fintype.card ι : ℝ) / Fintype.card (ZMod q) + Fintype.card ι * ρ <
      ∑ z : (Fin t → ι) × (Fin t → ι), if Compat b V z.1 z.2 then law w Y z.1 * law w X z.2 else 0 := by
    refine lt_of_lt_of_eq ?_ (compat_fraction b w V X Y).symm
    rw [ZMod.card, hρd, mul_div_cancel₀ _ hN.ne', add_sub_cancel, lt_div_iff₀ (mul_pos hy hx)]
    refine lt_of_le_of_lt (le_of_eq ?_) h
    ring
  obtain ⟨ψ, hψ, h1⟩ := exists_biased (fun z : (Fin t → ι) × (Fin t → ι) => law w Y z.1 * law w X z.2)
    (fun z => mul_nonneg (law_nonneg w hw0 _ _) (law_nonneg w hw0 _ _))
    (by rw [Fintype.sum_prod_type, ← sum_mul_sum, law_total w _ hx.ne', law_total w _ hy.ne', one_mul])
    (fun z => ((fun i => b (z.1 i)) ᵥ* V) ⬝ᵥ (fun i => b (z.2 i))) b ρ hρ.le
    (hbias.trans_eq (Fintype.sum_congr _ _ fun z => ite_iff Iff.rfl _))
  have h2 : ∑ z : (Fin t → ι) × (Fin t → ι), ((law w Y z.1 * law w X z.2 : ℝ) : ℂ) *
      ψ (((fun i => b (z.1 i)) ᵥ* V) ⬝ᵥ (fun i => b (z.2 i))) = ∑ x, (law ω X x : ℂ) * ∑ y, (law ω Y y : ℂ) *
        matrixPairing ψ hψ V hV (fun i => b (y i)) (fun i => b (x i)) := by
    rw [law_scale w p hp0.ne', law_scale w p hp0.ne', Fintype.sum_prod_type_right]
    refine Fintype.sum_congr _ _ fun x => ?_
    rw [mul_sum]
    refine Fintype.sum_congr _ _ fun y => ?_
    rw [matrixPairing_apply]
    push_cast
    ring
  rw [h2] at h1
  have hω0' (s) : 0 ≤ ω s := (hω0 s).le
  have h3 := (pow_le_pow_left₀ hρ.le h1 (4 * l ^ 2)).trans (two_sided (law ω X) (law_nonneg ω hω0' X)
    (law_total ω X hx'.ne') (law ω Y) (law_nonneg ω hω0' Y) (law_total ω Y hy'.ne')
    (fun x i => b (x i)) (fun y i => b (y i)) (matrixPairing ψ hψ V hV) l)
  have hqt : (0 : ℝ) < (q : ℝ) ^ t := by positivity
  have h4 : moment (law ω Y) (fun y i => b (y i)) l / Fintype.card (Fin t → ZMod q) ≤ weight ω Y ^ (-α) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, div_le_iff₀ hqt, mul_comm]
    exact moment_law_le b ω l α Y hy' (hl t Y)
  have h5 := h3.trans (mul_le_mul h4 (moment_law_le b ω l α X hx' (hl t X))
    (sum_nonneg fun _ _ => by positivity) (Real.rpow_nonneg hy'.le _))
  have h6 := solve_bound q p⁻¹ ρ α (1 + γ) (weight ω X * weight ω Y) t (4 * l ^ 2) (mul_pos hx' hy') hB0 hρ hα hQ
    (h5.trans_eq (by rw [Real.mul_rpow hx'.le hy'.le]; ring))
  have h7 : weight w X * weight w Y = weight ω X * weight ω Y * p ^ (2 * (t : ℝ)) := by
    rw [hω, weight_scale, weight_scale, show (2 : ℝ) * t = ((2 * t : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      two_mul, pow_add]
    field_simp
  rw [h7]
  refine (mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hp0.le _)).trans ?_
  rw [mul_assoc, Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le, ← Real.rpow_add hp0]
  refine (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hp0.le _)).trans_eq ?_
  congr 2
  ring

end FiniteMath.LawEvery
