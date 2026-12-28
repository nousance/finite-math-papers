module

public import FiniteMath.ExactWalk.Base

@[expose] public section

/-!
# Entry bounds for an orthogonal projector
-/

noncomputable section
namespace LazyWalk.Exact
open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {P : Matrix J J ℝ}

/-- The squared Euclidean norm of each row equals its diagonal entry. -/
theorem projector_row_sum (hs : Pᵀ = P) (hi : P * P = P) (i : J) :
    ∑ j, (P i j) ^ 2 = P i i := by
  have h : P * Pᵀ = P := by rw [hs, hi]
  have h' := congrArg (fun M : Matrix J J ℝ => M i i) h
  simpa only [Matrix.mul_apply, transpose_apply, sq] using h'

theorem projector_diag_bounds (hs : Pᵀ = P) (hi : P * P = P) (i : J) :
    0 ≤ P i i ∧ P i i ≤ 1 := by
  have he := projector_row_sum hs hi i
  constructor
  · exact (sum_nonneg fun j _ => sq_nonneg (P i j)).trans_eq he
  · have h : (P i i)^2 ≤ P i i :=
      (single_le_sum (f := fun j => (P i j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq he
    nlinarith

theorem projector_entry_abs (hs : Pᵀ = P) (hi : P * P = P) (i j : J) :
    |P i j| ≤ 1 := by
  have h : (P i j)^2 ≤ 1 :=
    ((single_le_sum (f := fun k => (P i k)^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans_eq
      (projector_row_sum hs hi i)).trans (projector_diag_bounds hs hi i).2
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end LazyWalk.Exact
