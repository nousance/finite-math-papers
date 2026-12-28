module

public import Review.ExpansionProof.SeriesProduct
public import Review.ExpansionProof.MarkedAlpha

@[expose] public section

/-!
# Ordinary block coefficients from actual signed copy systems

The distinguished-block recurrence for the labelled count has the
zero-block boundary conditions required by the formal exponential.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked.Series

open Finset Polynomial
open scoped Classical

/-- The ordinary exponential counts all fully active signed copy systems. -/
theorem unmarked_eq_alpha (t s : ℕ) : (unmarked t).coeff s = alpha t s :=
  unmarked_coeff alpha alpha_zero_zero alpha_diag alpha_succ
    alpha_eq_zero_of_lt alpha_eq_zero_of_gt t s

/-- A coefficient of the formal product, expressed through the counts
of ordinary blocks after deleting the marked labels. -/
theorem transition_eq_sum (d s : ℕ) :
    (transition (d+1)).coeff s =
      ∑ a ∈ Icc 2 (d+1), factor a *
        ((if a+1 ≤ s then alpha (d+1-a) (s-a-1) else 0) +
          (if a+2 ≤ s then alpha (d+1-a) (s-a-2) else 0)) := by
  simp only [transition_coeff,unmarked_eq_alpha]

theorem transition_support {d s : ℕ} (hs : s < d+2 ∨ 2*d+2 < s) :
    (transition (d+1)).coeff s = 0 :=
  transition_outside (by intro s t h; rw [unmarked_eq_alpha,alpha_eq_zero_of_lt h])
    (by intro s t h; rw [unmarked_eq_alpha,alpha_eq_zero_of_gt h]) hs

theorem transition_polynomial (d : ℕ) :
    transition (d+1) = ∑ i ∈ range (d+1),
      C ((transition (d+1)).coeff (d+2+i)) * X^(d+2+i) :=
  transition_as_sum (by intro s t h; rw [unmarked_eq_alpha,alpha_eq_zero_of_lt h])
    (by intro s t h; rw [unmarked_eq_alpha,alpha_eq_zero_of_gt h]) d

end FiniteMath.Boundary.Expansion.Marked.Series
end
