module

public import FiniteMath.FiniteLaw.JSSPivotSchur

@[expose] public section

/-!
# Transporting the elimination across the two fields

A pivot with nonzero determinant modulo q is invertible over the
q-adic integers. Its inverse commutes with both the reduction map
and the inclusion into the q-adic field. Thus the same integral shift
works for the two different conclusions about the residual matrix.
-/

noncomputable section
namespace JSS

open Matrix

variable {q n r m h : ℕ} [Fact q.Prime] {K : Type} [Field K]

theorem pivot_unit (X : Matrix (Fin n) (Fin n) ℤ_[q]) (i j : Fin r → Fin n)
    (hd : ((X.map PadicInt.toZMod).submatrix i j).det ≠ 0) :
    IsUnit (X.submatrix i j).det := by
  by_contra hn
  apply hd
  change (PadicInt.toZMod.mapMatrix (X.submatrix i j)).det = 0
  rw [← RingHom.map_det, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
  exact hn

theorem pivotShift_map (X : Matrix (Fin n) (Fin n) ℤ_[q]) (i j : Fin r → Fin n)
    (e : Fin m → Fin n) (f : Fin h → Fin n)
    (hu : IsUnit (X.submatrix i j).det) (φ : ℤ_[q] →+* K) :
    (X.submatrix e f + pivotShift X i j e f).map φ =
      (pivotRemainder (X.map φ) i j).submatrix e f := by
  have hinv : ((X.submatrix i j)⁻¹).map φ = ((X.submatrix i j).map φ)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero φ) (map_one φ)]
  rw [pivotShift, ← sub_eq_add_neg, Matrix.map_sub _ (map_sub φ), Matrix.map_mul,
    Matrix.map_mul, hinv, pivotRemainder_submatrix]
  rfl

theorem pivotShift_rank_le (X : Matrix (Fin n) (Fin n) ℤ_[q]) (i j : Fin r → Fin n)
    (e : Fin m → Fin n) (f : Fin h → Fin n)
    (hu : IsUnit (X.submatrix i j).det) :
    r + ((X.submatrix e f + pivotShift X i j e f).map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank ≤
      (X.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank := by
  let φ := algebraMap ℤ_[q] ℚ_[q]
  have hd : ((X.map φ).submatrix i j).det ≠ 0 := by
    change (φ.mapMatrix (X.submatrix i j)).det ≠ 0
    rw [← RingHom.map_det]
    exact (hu.map φ).ne_zero
  change r + ((X.submatrix e f + pivotShift X i j e f).map φ).rank ≤ (X.map φ).rank
  rw [pivotShift_map X i j e f hu φ]
  exact pivotRemainder_rank_le _ _ _ _ _ hd

end JSS
