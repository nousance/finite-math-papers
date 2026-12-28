module

public import Review.ExpansionProof.Model
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace FiniteMath.Boundary

open Matrix

/-- For square integer data, full rational row rank is equivalent to a
nonzero integer determinant. This includes the empty square. -/
theorem full_iff_det_ne_zero {j : ℕ} (A : ZMatrix j j) : full A ↔ A.det ≠ 0 := by
  have he : (A.map (Int.castRingHom ℚ)).det = (A.det : ℚ) := ((Int.castRingHom ℚ).map_det A).symm
  unfold full
  rw [Matrix.vecMul_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    he]
  simp

/-- The same rank test written after base change to the reals. -/
theorem full_iff_det_real_ne_zero {j : ℕ} (A : ZMatrix j j) :
    full A ↔ (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
  have he : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  rw [full_iff_det_ne_zero, he]
  simp

/-- Independence of a prescribed family of rows, with their original labels. -/
def independentRows {m l : ℕ} (I : Finset (Fin m)) (x : Sample m l) : Prop :=
  LinearIndependent ℝ fun i : ↥I => fun j => (vector (x j) i.val : ℝ)

end FiniteMath.Boundary
