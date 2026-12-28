module

public import FiniteMath.ExactWalk.Base
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Orthogonal projections and a common containing space

If R projects onto a space containing both images of P and Q, then
R−P and R−Q are orthogonal projections. The trace of their product
equals the sum of the squares of its entries. This bounds the trace deficit.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}

/-- Compress a matrix to full row rank by taking coordinates on its image. -/
theorem exists_full_row_factor {I : Type} [Fintype I] (B : Matrix I J ℝ) :
    ∃ A : Matrix (Fin B.rank) J ℝ, A.rank = B.rank ∧
      ∃ L : Matrix I (Fin B.rank) ℝ, B = L * A := by
  let e := (Module.finBasisOfFinrankEq ℝ _ B.finrank_range_mulVecLin).equivFun
  let f := e.toLinearMap.comp B.mulVecLin.rangeRestrict
  let g := B.mulVecLin.range.subtype.comp e.symm.toLinearMap
  refine ⟨f.toMatrix', ?_, g.toMatrix', ?_⟩
  · have hf : Function.Surjective f := e.surjective.comp B.mulVecLin.surjective_rangeRestrict
    have hs : Function.Surjective f.toMatrix'.mulVec := by
      simpa only [← Matrix.coe_mulVecLin, LinearMap.mulVecLin_toMatrix'] using hf
    simpa only [Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp hs
  · have hgf : g.comp f = B.mulVecLin := by
      apply LinearMap.ext
      intro x
      simp [g, f]
    rw [← LinearMap.toMatrix'_comp, hgf, Matrix.toMatrix'_mulVecLin]

private theorem trace_product_nonneg (X Y : Matrix J J ℝ)
    (hx : Xᵀ = X) (hxx : X * X = X) (hy : Yᵀ = Y) (hyy : Y * Y = Y) :
    0 ≤ Matrix.trace (X * Y) := by
  have h : 0 ≤ Matrix.trace ((X * Y) * (X * Y)ᵀ) := by
    rw [Matrix.trace]
    apply sum_nonneg
    intro i _
    rw [diag_apply, Matrix.mul_apply]
    exact sum_nonneg fun j _ => mul_self_nonneg ((X * Y) i j)
  rw [transpose_mul, hx, hy, ← Matrix.mul_assoc, Matrix.mul_assoc X Y Y,
    hyy, trace_mul_cycle, hxx] at h
  exact h

private theorem trace_complement (R P : Matrix J J ℝ)
    (hr : Rᵀ = R) (hrr : R * R = R) (hp : Pᵀ = P)
    (hpp : P * P = P) (hpr : P * R = P) :
    R * P = P ∧ (R - P)ᵀ = R - P ∧ (R - P) * (R - P) = R - P := by
  have hrp : R * P = P := by
    simpa only [transpose_mul, hr, hp] using congrArg Matrix.transpose hpr
  refine ⟨hrp, by rw [transpose_sub, hr, hp], ?_⟩
  rw [sub_mul, mul_sub, mul_sub, hrr, hrp, hpr, hpp, sub_self, sub_zero]

/-- The trace of PQ is at least the sum of the two projector traces minus
the trace of any projector containing both images. -/
theorem trace_common_projection (R P Q : Matrix J J ℝ)
    (hr : Rᵀ = R) (hrr : R * R = R) (hp : Pᵀ = P) (hpp : P * P = P) (hpr : P * R = P)
    (hq : Qᵀ = Q) (hqq : Q * Q = Q) (hqr : Q * R = Q) :
    Matrix.trace Q - Matrix.trace (P * Q) ≤ Matrix.trace R - Matrix.trace P := by
  obtain ⟨_, hx, hxx⟩ := trace_complement R P hr hrr hp hpp hpr
  obtain ⟨hrq, hy, hyy⟩ := trace_complement R Q hr hrr hq hqq hqr
  have h := trace_product_nonneg (R-P) (R-Q) hx hxx hy hyy
  rw [mul_sub, sub_mul, sub_mul, hrr, hpr, hrq, trace_sub, trace_sub, trace_sub] at h
  exact sub_nonneg.mp h

/-- Positive diagonal column scaling preserves the rank of both sets of equations. -/
theorem stack_rank_scaled (C : Matrix (Fin t) J ℝ) (w : J → ℝ)
    (hw : ∀ i, 0 < w i) (s : J → Bit) :
    (stack (C * diagonal w) s).rank = (stack C s).rank := by
  have he : stack (C * diagonal w) s = stack C s * diagonal w := by
    unfold stack mask
    rw [fromRows_mul, Matrix.mul_assoc, Matrix.mul_assoc, (commute_diagonal w _).eq]
  rw [he]
  apply rank_mul_eq_left_of_det_ne_zero
  rw [det_diagonal]
  exact (prod_pos fun i _ => hw i).ne'

end LazyWalk.Exact
