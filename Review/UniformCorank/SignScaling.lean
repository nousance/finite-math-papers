module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Scaling rows and columns by nonzero factors keeps the rank

Deterministic linear algebra used in
`docs/review-deliverables/2026-12-17/uniform-corank-target/proof.md`, §8,
**Corollary (fair bits)**: "multiply rows and columns of the (n+1) × (n+1)
sign matrix by signs so that the first row and column are all +1".

For a field `K`, a matrix `A : Matrix m n K` and vectors `u : m → K`,
`v : n → K` without zero entries (for instance with entries `±1`), the matrix
with entries `u i * A i j * v j` has the rank of `A`. It is stated for the
product `diagonal u * A * diagonal v` and for the entrywise formula.
-/

namespace UniformCorank

open Matrix

variable {K : Type*} [Field K]
variable {m n : Type*}

/-- A diagonal matrix without zero diagonal entries has a unit determinant. -/
theorem isUnit_det_diagonal_of_ne_zero [Fintype m] [DecidableEq m] (u : m → K)
    (hu : ∀ i, u i ≠ 0) :
    IsUnit (Matrix.diagonal u).det := by
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hu i

/-- Scaling the rows by nonzero factors keeps the rank. -/
theorem rank_diagonal_mul [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n K)
    (u : m → K) (hu : ∀ i, u i ≠ 0) :
    (Matrix.diagonal u * A).rank = A.rank :=
  rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_diagonal_of_ne_zero u hu)

/-- Scaling the columns by nonzero factors keeps the rank. -/
theorem rank_mul_diagonal [Fintype n] [DecidableEq n] (A : Matrix m n K) (v : n → K)
    (hv : ∀ j, v j ≠ 0) :
    (A * Matrix.diagonal v).rank = A.rank :=
  rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_diagonal_of_ne_zero v hv)

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **A, product form.** If `u` and `v` have no zero entry, then
`diagonal u * A * diagonal v` has the rank of `A`.

Supports proof.md §8, Corollary (fair bits): "multiply rows and columns of the
(n+1) × (n+1) sign matrix by signs". -/
theorem rank_diagonal_mul_mul_diagonal (A : Matrix m n K) (u : m → K) (v : n → K)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (Matrix.diagonal u * A * Matrix.diagonal v).rank = A.rank := by
  rw [rank_mul_diagonal _ v hv, rank_diagonal_mul A u hu]

/-- The entrywise formula for `diagonal u * A * diagonal v`. -/
theorem diagonal_mul_mul_diagonal_eq (A : Matrix m n K) (u : m → K) (v : n → K) :
    Matrix.diagonal u * A * Matrix.diagonal v = Matrix.of fun i j => u i * A i j * v j := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]

/-- **A, entrywise form.** If `u` and `v` have no zero entry, then the matrix
with entries `u i * A i j * v j` has the rank of `A`.

Supports proof.md §8, Corollary (fair bits): "multiply rows and columns of the
(n+1) × (n+1) sign matrix by signs". -/
theorem rank_scale_rows_cols (A : Matrix m n K) (u : m → K) (v : n → K)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    (Matrix.of fun i j => u i * A i j * v j).rank = A.rank := by
  rw [← diagonal_mul_mul_diagonal_eq, rank_diagonal_mul_mul_diagonal A u v hu hv]

/-- **A, signs.** If every entry of `u` and of `v` is `1` or `-1`, the matrix
with entries `u i * A i j * v j` has the rank of `A`. -/
theorem rank_scale_rows_cols_of_signs (A : Matrix m n K) (u : m → K) (v : n → K)
    (hu : ∀ i, u i = 1 ∨ u i = -1) (hv : ∀ j, v j = 1 ∨ v j = -1) :
    (Matrix.of fun i j => u i * A i j * v j).rank = A.rank := by
  refine rank_scale_rows_cols A u v (fun i => ?_) (fun j => ?_)
  · rcases hu i with h | h <;> simp [h]
  · rcases hv j with h | h <;> simp [h]

end UniformCorank
