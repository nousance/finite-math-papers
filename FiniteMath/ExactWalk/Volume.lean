module

public import FiniteMath.ExactWalk.VolumeBase
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# Gram determinant under one column scaling

Replacing one column by c times itself changes its outer product by
the factor c² - 1. A rank-one determinant identity reduces the ratio of
Gram determinants to the diagonal of the original row projector.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}

private def gramColumn (A : Matrix (Fin t) J ℝ) (j : J) : Matrix (Fin t) Unit ℝ :=
  Matrix.of fun i _ => A i j

private def gramRow (A : Matrix (Fin t) J ℝ) (j : J) (c : ℝ) : Matrix Unit (Fin t) ℝ :=
  Matrix.of fun _ i => (c^2 - 1) * A i j

private theorem gram_stretch (A : Matrix (Fin t) J ℝ) (j : J) (c : ℝ) :
    (A * diagonal (stretch j c)) * (A * diagonal (stretch j c))ᵀ =
      A * Aᵀ + gramColumn A j * gramRow A j c := by
  ext r s
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs => rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_diagonal, gramColumn, gramRow,
    Matrix.of_apply, Fintype.sum_unique]
  have hterm (i : J) : A r i * stretch j c i * (A s i * stretch j c i) =
      A r i * A s i + if i = j then A r j * ((c^2 - 1) * A s j) else 0 := by
    by_cases hi : i = j
    · subst i
      simp only [stretch, ite_true]
      ring
    · simp [stretch, hi]
  simp_rw [hterm]
  rw [sum_add_distrib]
  simp

/-- The determinant identity allows arbitrary real scaling, including deletion at c = 0. -/
theorem gram_update_of_rank (A : Matrix (Fin t) J ℝ) (h : A.rank = t) (j : J) (c : ℝ) :
    ((A * diagonal (stretch j c)) * (A * diagonal (stretch j c))ᵀ).det =
      (A * Aᵀ).det * (1 + (c^2 - 1) * rowProj A j j) := by
  rw [gram_stretch, Matrix.det_add_mul _ _ (gram_det_unit A h), Matrix.det_unique (n := Unit),
    Matrix.add_apply, Matrix.one_apply_eq]
  simp only [rowProj, Matrix.mul_apply, gramColumn, gramRow, Matrix.of_apply,
    Matrix.transpose_apply, mul_assoc, ← Finset.mul_sum]

/-- A chosen column basis suffices to use the determinant identity at the current matrix. -/
theorem gram_update (A : Matrix (Fin t) J ℝ) {u : Fin t ↪ J}
    (hu : goodBasis A u) (j : J) (c : ℝ) :
    ((A * diagonal (stretch j c)) * (A * diagonal (stretch j c))ᵀ).det =
      (A * Aᵀ).det * (1 + (c^2 - 1) * rowProj A j j) :=
  gram_update_of_rank A (rank_eq_of_goodBasis A hu) j c

end LazyWalk.Exact
