module

public import Review.MarginCostProof.Split
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # Fourier inversion in all line sums

The columns are independent with arbitrary, possibly different, finite weights.
One phase per row and one phase per column impose the line sums. -/

noncomputable section
namespace MarginCost
open Finset MeasureTheory
open scoped Real Classical ComplexConjugate

lemma e_conj (x : T) : e x * conj (e x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, e_norm]; simp

/-- Orthogonality of the characters of the circle. -/
lemma orthogonal (a b : ℕ) :
    ∫ x : T, e x ^ a * conj (e x) ^ b = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [← mul_pow, e_conj]
  have key : ∀ s : T, ∫ x : T, e x ^ a * conj (e x) ^ b =
      (e s ^ a * conj (e s) ^ b) * ∫ x : T, e x ^ a * conj (e x) ^ b := by
    intro s
    conv_lhs => rw [← integral_add_right_eq_self _ s]
    rw [← integral_const_mul]
    congr 1; funext x
    simp only [e_add, map_mul, mul_pow]; ring
  have d : (a : ℝ) - b ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast h
  have k := key ((1 / (2 * (a - b)) : ℝ) : T)
  have val : e ((1 / (2 * (a - b)) : ℝ) : T) ^ a * conj (e ((1 / (2 * (a - b)) : ℝ) : T)) ^ b = -1 := by
    rw [e_coe, ← Complex.exp_conj, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
      ← Complex.exp_pi_mul_I]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have d' : (a : ℂ) - b ≠ 0 := by exact_mod_cast d
    push_cast
    field_simp
    ring
  rw [val] at k
  have : 2 * ∫ x : T, e x ^ a * conj (e x) ^ b = 0 := by linear_combination k
  simpa using this

/-- The transform of a weight on the binary columns. -/
def transform {M : ℕ} (w : (Fin M → Bool) → ℝ) (y : Fin M → T) : ℂ :=
  ∑ c, (w c : ℂ) * ∏ i, (if c i then e (y i) else 1)

@[fun_prop] lemma continuous_transform {M : ℕ} (w : (Fin M → Bool) → ℝ) :
    Continuous (transform w) := by
  unfold transform
  apply continuous_finsetSum
  intro c _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  split_ifs <;> fun_prop

lemma prod_bits {M : ℕ} (c : Fin M → Bool) (z : ℂ) :
    ∏ i, (if c i then z else 1) = z ^ ∑ i, (c i).toNat := by
  rw [← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  cases c i <;> simp

/-- One column phase selects the weight with a given sum. -/
lemma column_select {M : ℕ} (w : (Fin M → Bool) → ℝ) (y : Fin M → T) (t : ℕ) :
    ∫ u : T, transform w (fun i => y i + u) * conj (e u) ^ t =
      transform (fun c => if ∑ i, (c i).toNat = t then w c else 0) y := by
  have ex : ∀ u : T, transform w (fun i => y i + u) * conj (e u) ^ t =
      ∑ c, ((w c : ℂ) * ∏ i, (if c i then e (y i) else 1)) *
        (e u ^ (∑ i, (c i).toNat) * conj (e u) ^ t) := by
    intro u
    unfold transform
    rw [sum_mul]
    apply sum_congr rfl
    intro c _
    rw [← prod_bits c (e u)]
    have : ∏ i, (if c i then e (y i + u) else 1) =
        (∏ i, (if c i then e (y i) else 1)) * ∏ i, (if c i then e u else 1) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      split_ifs <;> simp [e_add]
    rw [this]; ring
  simp_rw [ex]
  rw [integral_finsetSum]
  · unfold transform
    apply sum_congr rfl
    intro c _
    rw [integral_const_mul, orthogonal]
    by_cases h : ∑ i, (c i).toNat = t <;> simp [h]
  · intro c _
    exact integrable_of_continuous (by fun_prop)

/-- Product integrals over the row phases. -/
lemma rows_select {M : ℕ} (a r : Fin M → ℕ) :
    ∫ y : Fin M → T, ∏ i, (e (y i) ^ a i * conj (e (y i)) ^ r i) = if a = r then 1 else 0 := by
  rw [integral_fintype_prod_volume_eq_prod (𝕜 := ℂ)
    (fun i (x : T) => e x ^ a i * conj (e x) ^ r i)]
  simp_rw [orthogonal]
  by_cases h : a = r
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- The total weight of the tables, written by columns, with prescribed line sums. -/
def restricted {M n : ℕ} (w : Fin n → (Fin M → Bool) → ℝ) (r : Fin M → ℕ) (t : Fin n → ℕ) : ℝ :=
  ∑ Z : Fin n → Fin M → Bool,
    if (∀ i, ∑ j, (Z j i).toNat = r i) ∧ (∀ j, ∑ i, (Z j i).toNat = t j) then ∏ j, w j (Z j) else 0

theorem inversion {M n : ℕ} (w : Fin n → (Fin M → Bool) → ℝ) (r : Fin M → ℕ) (t : Fin n → ℕ) :
    (restricted w r t : ℂ) = ∫ y : Fin M → T, (∏ i, conj (e (y i)) ^ r i) *
      ∏ j, ∫ u : T, transform (w j) (fun i => y i + u) * conj (e u) ^ t j := by
  simp_rw [column_select]
  have ex : ∀ y : Fin M → T, (∏ i, conj (e (y i)) ^ r i) *
      ∏ j, transform (fun c => if ∑ i, (c i).toNat = t j then w j c else 0) y =
      ∑ Z : Fin n → Fin M → Bool,
        ((∏ j, (if ∑ i, (Z j i).toNat = t j then w j (Z j) else 0) : ℝ) : ℂ) *
          ∏ i, (e (y i) ^ (∑ j, (Z j i).toNat) * conj (e (y i)) ^ r i) := by
    intro y
    unfold transform
    rw [Finset.prod_univ_sum, mul_sum, Fintype.piFinset_univ]
    apply sum_congr rfl
    intro Z _
    rw [prod_mul_distrib, prod_comm, prod_mul_distrib, Complex.ofReal_prod]
    have : ∏ i, ∏ j, (if Z j i then e (y i) else 1) = ∏ i, e (y i) ^ (∑ j, (Z j i).toNat) :=
      prod_congr rfl fun i _ => prod_bits (fun j => Z j i) _
    rw [this]; ring
  simp_rw [ex]
  rw [integral_finsetSum]
  · unfold restricted
    push_cast
    apply sum_congr rfl
    intro Z _
    rw [integral_const_mul, rows_select]
    by_cases h1 : ∀ i, ∑ j, (Z j i).toNat = r i
    · have h1' : (fun i => ∑ j, (Z j i).toNat) = r := funext h1
      rw [ite_eq_left h1', mul_one]
      by_cases h2 : ∀ j, ∑ i, (Z j i).toNat = t j
      · simp [h1, h2]
      · rw [ite_eq_right fun h => h2 h.2]
        push Not at h2
        obtain ⟨j, hj⟩ := h2
        exact (prod_eq_zero (mem_univ j) (by simp [hj])).symm
    · have h1' : (fun i => ∑ j, (Z j i).toNat) ≠ r := fun h => h1 (congrFun h)
      rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1', mul_zero, Complex.ofReal_zero]
  · intro Z _
    exact integrable_of_continuous (by fun_prop)

/-- Fourier inversion bounds the weight by an integral of moduli. -/
theorem inversion_le {M n : ℕ} (w : Fin n → (Fin M → Bool) → ℝ) (r : Fin M → ℕ) (t : Fin n → ℕ) :
    restricted w r t ≤ ∫ y : Fin M → T, ∏ j, ∫ u : T, ‖transform (w j) (fun i => y i + u)‖ := by
  have cont : ∀ j, Continuous fun y : Fin M → T => ∫ u : T, ‖transform (w j) (fun i => y i + u)‖ := by
    intro j
    have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure T))
      (f := fun (y : Fin M → T) (u : T) => ‖transform (w j) (fun i => y i + u)‖) (s := Set.univ)
      (by simp only [Function.uncurry_def]; fun_prop) isCompact_univ
    rw [Measure.restrict_univ] at h
    exact h
  have h := inversion w r t
  calc restricted w r t ≤ ‖(restricted w r t : ℂ)‖ := by
        rw [Complex.norm_real]; exact le_abs_self _
    _ ≤ _ := by
        rw [h]
        apply norm_integral_le_of_norm_le (integrable_of_continuous (by fun_prop))
        refine Filter.Eventually.of_forall fun y => ?_
        rw [norm_mul, norm_prod, norm_prod]
        have : ∏ i, ‖conj (e (y i)) ^ r i‖ = 1 := by simp [e_norm]
        rw [this, one_mul]
        apply prod_le_prod₀ fun _ _ => norm_nonneg _
        intro j _
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        congr 1; funext u
        simp [e_norm]

/-- Independent bits of the same parameter have a product transform. -/
lemma transform_bits {M : ℕ} (p : ℝ) (y : Fin M → T) :
    transform (fun c => ∏ i, (if c i then p else 1 - p)) y =
      ∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * e (y i)) := by
  have := (Finset.prod_univ_sum (fun _ : Fin M => (univ : Finset Bool))
    (fun i b => (if b then (p : ℂ) * e (y i) else ((1 - p : ℝ) : ℂ))))
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Fintype.piFinset_univ] at this
  rw [show (∏ i, (((1 - p : ℝ) : ℂ) + (p : ℂ) * e (y i))) = _ from
    prod_congr rfl fun _ _ => add_comm _ _, this]
  unfold transform
  apply sum_congr rfl
  intro c _
  rw [Complex.ofReal_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  split_ifs <;> simp

theorem bits_le {M n : ℕ} (p : ℝ) (r : Fin M → ℕ) (t : Fin n → ℕ) :
    restricted (fun _ c => ∏ i, (if c i then p else 1 - p)) r t ≤
      ∫ y : Fin M → T, Psi p y ^ n := by
  refine (inversion_le _ r t).trans (le_of_eq ?_)
  congr 1; funext y
  rw [prod_const, card_univ, Fintype.card_fin]
  congr 1
  unfold Psi
  congr 1; funext u
  rw [transform_bits, norm_prod]
  rfl

end MarginCost
