module

public import FiniteMath.ExactWalk.Base

@[expose] public section

/-!
# Row projection and a single column scaling
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}

/-- Orthogonal projector onto the rows when A has full row rank. -/
def rowProj (A : Matrix (Fin t) J ℝ) : Matrix J J ℝ := Aᵀ * (A * Aᵀ)⁻¹ * A

/-- Diagonal entries for rescaling column j alone by a real factor c. -/
def stretch (j : J) (c : ℝ) : J → ℝ := fun i => if i = j then c else 1

/-- A nonsingular square selection of columns witnesses full row rank. -/
theorem rank_eq_of_goodBasis (A : Matrix (Fin t) J ℝ) {u : Fin t ↪ J}
    (hu : goodBasis A u) : A.rank = t := by
  have h := A.rank_submatrix_le id u
  rw [rank_of_det_ne_zero hu, Fintype.card_fin] at h
  exact le_antisymm (A.rank_le_card_height.trans (Fintype.card_fin t).le) h

/-- Full row rank makes the Gram matrix invertible. -/
theorem gram_det_unit (A : Matrix (Fin t) J ℝ) (h : A.rank = t) :
    IsUnit (A * Aᵀ).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit,
    Matrix.mulVec_surjective_iff_rank_eq_card, rank_self_mul_transpose, h, Fintype.card_fin]

theorem gram_det_ne_zero (A : Matrix (Fin t) J ℝ) {u : Fin t ↪ J}
    (hu : goodBasis A u) : (A * Aᵀ).det ≠ 0 :=
  (gram_det_unit A (rank_eq_of_goodBasis A hu)).ne_zero

theorem rowProj_symmetric (A : Matrix (Fin t) J ℝ) : (rowProj A)ᵀ = rowProj A := by
  rw [rowProj, transpose_mul, transpose_mul, transpose_nonsing_inv, transpose_mul,
    transpose_transpose, ← Matrix.mul_assoc]

/-- Projection fixes each row. -/
theorem mul_rowProj (A : Matrix (Fin t) J ℝ) (h : A.rank = t) :
    A * rowProj A = A := by
  rw [rowProj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (gram_det_unit A h), Matrix.one_mul]

theorem rowProj_idempotent_of_rank (A : Matrix (Fin t) J ℝ) (h : A.rank = t) :
    rowProj A * rowProj A = rowProj A := by
  calc
    _ = (Aᵀ * (A * Aᵀ)⁻¹) * (A * rowProj A) := Matrix.mul_assoc _ _ _
    _ = _ := by rw [mul_rowProj A h]; rfl

theorem rowProj_idempotent (A : Matrix (Fin t) J ℝ) {u : Fin t ↪ J}
    (hu : goodBasis A u) : rowProj A * rowProj A = rowProj A :=
  rowProj_idempotent_of_rank A (rank_eq_of_goodBasis A hu)

/-- A principal minor of order t equals the squared column volume divided
by the Gram determinant. The identity also holds for a singular Gram matrix. -/
theorem rowProj_minor (A : Matrix (Fin t) J ℝ) (u : Fin t ↪ J) :
    ((rowProj A).submatrix u u).det = (A.submatrix id u).det ^ 2 / (A * Aᵀ).det := by
  have h : (rowProj A).submatrix u u =
      (A.submatrix id u)ᵀ * (A * Aᵀ)⁻¹ * A.submatrix id u := by
    ext i j
    simp only [rowProj, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
  rw [h, det_mul, det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv,
    div_eq_mul_inv, sq]
  ring

end LazyWalk.Exact
