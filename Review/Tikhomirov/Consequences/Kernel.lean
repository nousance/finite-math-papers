module

public import Review.Tikhomirov.Statements
public import Review.Tikhomirov.Reduction.Smin
public import Review.Tikhomirov.Reduction.BernMat

@[expose] public section

/-!
# Singular matrices have `smin = 0`; the `±1` matrix as a shifted Bernoulli matrix

Linear algebra behind the consequences of Theorem A drawn in TeX 119-124.

* `exists_sphere_mulVec_eq_zero`: a real square matrix of determinant zero
  annihilates a unit vector; hence `smin A = 0` (`smin_eq_zero_of_det_eq_zero`).
  Only `smin A ≤ 0` is used.
* `prob_det_eq_zero_le`: the step "`t → 0`". If
  `P{s_min(B_n(p) + s 1 1ᵀ) ≤ t/√n} ≤ b + C t` for every `t > 0`, then
  `P{B_n(p) + s 1 1ᵀ is singular} ≤ b`.
* `signMat_eq_smul`: the `±1` matrix of an outcome is `2 (B - (1/2) 1 1ᵀ)`, so it
  is singular iff `B - (1/2) 1 1ᵀ` is (`det_signMat_eq_zero_iff`). This is
  "applied with `p = 1/2` and `s = -1/2`" of TeX 123-124.
* `det_shiftMat_zero_of_col_false`, `det_signMat_eq_zero_of_cols_eq`: a zero
  column of `B`, respectively two equal columns of the `±1` matrix, give
  determinant zero.
-/

namespace Tikhomirov.Consequences

open Finset

noncomputable section

/-! ## Determinant zero and the smallest singular value -/

theorem l2norm_zero (n : ℕ) : l2norm (0 : Fin n → ℝ) = 0 := by
  simp [l2norm]

/-- A real square matrix of determinant zero annihilates a unit vector. -/
theorem exists_sphere_mulVec_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.det = 0) :
    ∃ x ∈ sphere n, A.mulVec x = 0 := by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨fun i => v i / l2norm v, Reduction.normalize_mem_sphere hv, ?_⟩
  funext i
  have hi := congrFun hAv i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  exact (Reduction.sum_mul_div (fun j => A i j) v (l2norm v)).trans (by simp only [hi, zero_div])

/-- `s_min(A) ≤ 0` for a singular square matrix `A`. -/
theorem smin_le_zero_of_det_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.det = 0) :
    smin A ≤ 0 := by
  obtain ⟨x, hx, hAx⟩ := exists_sphere_mulVec_eq_zero h
  have h1 := Reduction.smin_le_l2norm A hx
  rw [hAx, l2norm_zero] at h1
  exact h1

/-- `s_min(A) = 0` for a singular square matrix `A`. -/
theorem smin_eq_zero_of_det_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.det = 0) :
    smin A = 0 := by
  obtain ⟨x, hx, _⟩ := exists_sphere_mulVec_eq_zero h
  exact le_antisymm (smin_le_zero_of_det_eq_zero h)
    (Reduction.smin_nonneg (Reduction.pos_of_mem_sphere hx) A)

/-- **The step `t → 0`** (TeX 119-122). If
`P{s_min(B_n(p) + s 1 1ᵀ) ≤ t/√n} ≤ b + C t` for every `t > 0`, then
`P{det(B_n(p) + s 1 1ᵀ) = 0} ≤ b`: a singular matrix has `s_min = 0 ≤ t/√n`
for every `t > 0`. -/
theorem prob_det_eq_zero_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) {n : ℕ} {b C : ℝ}
    (hC : 0 < C)
    (h : ∀ t : ℝ, 0 < t →
      prob (bernMat p (Fin n) (Fin n)) (fun M => smin (shiftMat s M) ≤ t / Real.sqrt n)
        ≤ b + C * t) :
    prob (bernMat p (Fin n) (Fin n)) (fun M => (shiftMat s M).det = 0) ≤ b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have ht : 0 < η / C := div_pos hη hC
  have h1 := h (η / C) ht
  rw [mul_div_cancel₀ η hC.ne'] at h1
  refine le_trans (prob_mono (isLaw_bernMat hp0 hp1 _ _).nonneg fun M hM => ?_) h1
  exact (smin_le_zero_of_det_eq_zero hM).trans (div_nonneg ht.le (Real.sqrt_nonneg _))

/-! ## The `±1` matrix -/

/-- The `±1` matrix of an outcome is `2 (B - (1/2) 1 1ᵀ)`. -/
theorem signMat_eq_smul {n : ℕ} (M : Fin n → Fin n → Bool) :
    signMat M = (2 : ℝ) • shiftMat (-1 / 2) M := by
  ext i j
  simp only [signMat, shiftMat, bit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  cases M i j <;> norm_num

/-- The `±1` matrix is singular iff `B - (1/2) 1 1ᵀ` is. -/
theorem det_signMat_eq_zero_iff {n : ℕ} (M : Fin n → Fin n → Bool) :
    (signMat M).det = 0 ↔ (shiftMat (-1 / 2) M).det = 0 := by
  have h2 : (2 : ℝ) ^ Fintype.card (Fin n) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [signMat_eq_smul, Matrix.det_smul]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left h2, fun h => by rw [h, mul_zero]⟩

/-! ## Explicit singular outcomes -/

/-- If a column of the outcome is zero, `B` is singular. -/
theorem det_shiftMat_zero_of_col_false {n : ℕ} (M : Fin n → Fin n → Bool) (j : Fin n)
    (h : ∀ i, M i j = false) : (shiftMat 0 M).det = 0 := by
  refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
  simp only [shiftMat, Matrix.of_apply, bit]
  rw [h i]
  simp

/-- If two columns of the outcome are equal, the `±1` matrix is singular. -/
theorem det_signMat_eq_zero_of_cols_eq {n : ℕ} (M : Fin n → Fin n → Bool) {j j' : Fin n}
    (hjj : j ≠ j') (h : ∀ i, M i j = M i j') : (signMat M).det = 0 := by
  refine Matrix.det_zero_of_column_eq hjj fun i => ?_
  simp only [signMat, Matrix.of_apply]
  rw [h i]

end

end Tikhomirov.Consequences
