module

public import FiniteMath.ExactWalk.TraceRank
public import FiniteMath.ExactWalk.VolumeBase

@[expose] public section

/-!
# The trace deficit of a masked projection

Use the projector on all rows of the stack as the common containing
projection. This compares the loss of trace directly to the number of
independent constraints added by the mask.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}

/-- Cyclically permuting the factors in the trace cancels the Gram matrix. -/
theorem trace_rowProj (A : Matrix (Fin t) J ℝ) (h : A.rank = t) :
    Matrix.trace (rowProj A) = (t : ℝ) := by
  rw [rowProj, trace_mul_cycle, Matrix.mul_nonsing_inv _ (gram_det_unit A h),
    trace_one, Fintype.card_fin]

/-- Project onto the rows of a possibly redundant list of equations. -/
theorem exists_row_projection {I : Type} [Fintype I] (B : Matrix I J ℝ) :
    ∃ R : Matrix J J ℝ, Rᵀ = R ∧ R * R = R ∧ B * R = B ∧
      Matrix.trace R = (B.rank : ℝ) := by
  obtain ⟨A, hA, L, hL⟩ := exists_full_row_factor B
  refine ⟨rowProj A, rowProj_symmetric A, rowProj_idempotent_of_rank A hA,
    ?_, trace_rowProj A hA⟩
  calc
    B * rowProj A = L * A * rowProj A := congrArg (· * rowProj A) hL
    _ = L * A := by rw [Matrix.mul_assoc, mul_rowProj A hA]
    _ = B := hL.symm

private lemma trace_mask_square (s : J → Bit) : mask s * mask s = 1 := by
  have h : ∀ a : Bit, sign a * sign a = 1 := by decide
  rw [mask, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [neg_mul_neg]
  exact_mod_cast h (s i)

private theorem trace_mask_bound (P T R : Matrix J J ℝ)
    (hp : Pᵀ = P) (hpp : P * P = P) (ht : Tᵀ = T) (htt : T * T = 1)
    (hr : Rᵀ = R) (hrr : R * R = R) (hpr : P * R = P) (hptr : P * T * R = P * T) :
    Matrix.trace P - Matrix.trace (P * T * P * T) ≤ Matrix.trace R - Matrix.trace P := by
  have hq : (T * P * T)ᵀ = T * P * T := by
    rw [transpose_mul, transpose_mul, ht, hp, Matrix.mul_assoc]
  have hqq : T * P * T * (T * P * T) = T * P * T := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (T * P) T T,
      htt, Matrix.mul_one, Matrix.mul_assoc T P P, hpp]
  have hqr : T * P * T * R = T * P * T := by
    rw [Matrix.mul_assoc T P T, Matrix.mul_assoc, hptr]
  have h := trace_common_projection R P (T * P * T) hr hrr hp hpp hpr hq hqq hqr
  rw [trace_mul_cycle T P T, htt, Matrix.one_mul,
    ← Matrix.mul_assoc P _ T, ← Matrix.mul_assoc P T P] at h
  exact h

/-- Stacking the masked rows costs at least the trace deficit. -/
theorem trace_le_extra (A : Matrix (Fin t) J ℝ) (hA : A.rank = t) (s : J → Bit) :
    let P := rowProj A
    Matrix.trace P - Matrix.trace (P * mask s * P * mask s) ≤ (extra A s : ℝ) := by
  obtain ⟨R, hr, hrr, hfix, htr⟩ := exists_row_projection (stack A s)
  rw [stack, fromRows_mul, fromRows_inj.eq_iff] at hfix
  have hpr : rowProj A * R = rowProj A := by
    rw [rowProj, Matrix.mul_assoc, hfix.1]
  have hptr : rowProj A * mask s * R = rowProj A * mask s := by
    rw [rowProj, Matrix.mul_assoc _ A (mask s), Matrix.mul_assoc, hfix.2]
  refine (trace_mask_bound (rowProj A) (mask s) R (rowProj_symmetric A)
    (rowProj_idempotent_of_rank A hA) (diagonal_transpose _) (trace_mask_square s)
    hr hrr hpr hptr).trans ?_
  rw [htr, trace_rowProj A hA, sub_le_iff_le_add, extra]
  exact_mod_cast (show (stack A s).rank ≤ (stack A s).rank - t + t by omega)

/-- The projector of the scaled matrix has trace equal to its row count. -/
theorem trace_scaled_eq (C : Matrix (Fin t) J ℝ) (w : J → ℝ) {u : Fin t ↪ J}
    (hu : goodBasis (C * diagonal w) u) :
    Matrix.trace (rowProj (C * diagonal w)) = (t : ℝ) :=
  trace_rowProj _ (rank_eq_of_goodBasis _ hu)

/-- Scaling can change the projector while the rank increment remains fixed. -/
theorem trace_scaled_le_extra (C : Matrix (Fin t) J ℝ) (w : J → ℝ)
    (hw : ∀ i, 0 < w i) {u : Fin t ↪ J} (hu : goodBasis (C * diagonal w) u) (s : J → Bit) :
    let P := rowProj (C * diagonal w)
    Matrix.trace P - Matrix.trace (P * mask s * P * mask s) ≤ (extra C s : ℝ) := by
  have h := trace_le_extra _ (rank_eq_of_goodBasis _ hu) s
  simpa only [extra, stack_rank_scaled C w hw s] using h

end LazyWalk.Exact
