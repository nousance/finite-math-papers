module

public import FiniteMath.ExactWalk.RealWalkField

@[expose] public section

/-!
# Fair signs and lazy returns for real matrices

The same integer walk can be measured with the dimension of the
rational span of the columns or with ordinary real rank. The former
gives the stronger comparison when these dimensions differ.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I : Type} [Fintype I] {N : Type*} {p : ℝ}

/-- Probability that a real matrix maps a uniform sign vector to b. -/
def realSignMass (A : Matrix N I ℝ) (b : N → ℝ) : ℝ :=
  (∑ x : I → Bit, if A *ᵥ (fun i => (sign (x i) : ℝ)) = b then (1 : ℝ) else 0) /
    2 ^ Fintype.card I

/-- Probability of a return for independent lazy steps on the columns. -/
def realLazyMass (p : ℝ) (A : Matrix N I ℝ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if A *ᵥ (fun i => (jump (y i) : ℝ)) = 0 then 1 else 0)

theorem realSignMass_eq (A : Matrix N I ℝ) (b : N → ℝ) :
    realSignMass A b = vectorSignMass A.col b := by
  simp only [realSignMass, vectorSignMass, mulVec_intCast_eq_sum]

theorem realLazyMass_eq (p : ℝ) (A : Matrix N I ℝ) :
    realLazyMass p A = vectorLazyMass p A.col := by
  simp only [realLazyMass, vectorLazyMass, mulVec_intCast_eq_sum]

/-- Real column rank is bounded by the dimension of the rational span
of those same real columns. -/
theorem real_rank_le_rat (A : Matrix N I ℝ) :
    A.rank ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) :=
  span_finrank_le_rat ℝ A.col

/-- The rational dimension bound for a real matrix. -/
theorem real_comparison_rat (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℝ) (b : N → ℝ) :
    (2 * (1 - 4*p + 6*p^2)) ^ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) *
      realSignMass A b ≤ realLazyMass p A := by
  rw [realSignMass_eq, realLazyMass_eq]
  exact vector_comparison hp hle A.col b

/-- Equality for the rational dimension uses rational independence. -/
theorem real_comparison_rat_eq_iff (hp : 0 < p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℝ) (b : N → ℝ) :
    (2 * (1 - 4*p + 6*p^2)) ^ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) *
      realSignMass A b = realLazyMass p A ↔ b = 0 ∧ SignedPairs ℚ A.col := by
  rw [realSignMass_eq, realLazyMass_eq]
  exact vector_comparison_eq_iff hp hle A.col b

/-- The ordinary real rank comparison. -/
theorem real_comparison (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℝ) (b : N → ℝ) :
    (2 * (1 - 4*p + 6*p^2)) ^ A.rank * realSignMass A b ≤ realLazyMass p A := by
  rw [realSignMass_eq, realLazyMass_eq]
  exact field_comparison ℝ hp hle A.col b

/-- If the rank drops over the reals, the ordinary comparison is strict
at every target, including at the endpoint p = 0. -/
theorem real_comparison_strict_of_rank_lt (hp : 0 ≤ p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℝ) (b : N → ℝ)
    (hr : A.rank < Module.finrank ℚ (Submodule.span ℚ (Set.range A.col))) :
    (2 * (1 - 4*p + 6*p^2)) ^ A.rank * realSignMass A b < realLazyMass p A := by
  rw [realSignMass_eq, realLazyMass_eq]
  exact vector_comparison_strict_of_lt hp hle A.col b hr

/-- Equality for the ordinary rank uses real independence. The target
must be zero and all nonzero columns must occur in signed pairs. -/
theorem real_comparison_eq_iff (hp : 0 < p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℝ) (b : N → ℝ) :
    (2 * (1 - 4*p + 6*p^2)) ^ A.rank * realSignMass A b = realLazyMass p A ↔
      b = 0 ∧ SignedPairs ℝ A.col := by
  rw [realSignMass_eq, realLazyMass_eq]
  exact field_comparison_eq_iff ℝ hp hle A.col b

end LazyWalk.Exact
