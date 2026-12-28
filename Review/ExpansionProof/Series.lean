module

public import Review.ExpansionProof.SeriesCounts
public import Review.ExpansionProof.MarkedSum

@[expose] public section

/-!
# The generating function for the transition polynomial in §18

The coefficient of `z^(d+1) X^s` in
`X(1+X)/2 · (exp(2zX)-1)^2 · exp((exp(2zX)-1-2zX)/(2z))`
is the number of gain-two members on `s` specified labels divided by
`s!`. The series is formal in `z` with polynomial coefficients in `X`.
The quotient by `2z` is justified by `Series.ordinary_identity`.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked

open Finset
open scoped Classical Polynomial

/-- Extraction in both variables agrees with the labelled count at every
degree, including zero coefficients outside the active support range. -/
theorem series_coeff (d s : ℕ) : (Series.transition (d+1)).coeff s = coeff d s :=
  (Series.transition_eq_sum d s).trans (coeff_sum d s).symm

theorem series_count (d s : ℕ) :
    (Series.transition (d+1)).coeff s * (s.factorial : ℝ) = count d s := by
  rw [series_coeff,coeff,div_mul_cancel₀ _ (by positivity)]

/-- Coefficient extraction as a polynomial identity before evaluating `X`. -/
theorem series_polynomial (d : ℕ) :
    Series.transition (d+1) =
      ∑ i ∈ range (d+1), Polynomial.C (coeff d (d+2+i)) * Polynomial.X ^ (d+2+i) := by
  simpa only [series_coeff] using Series.transition_polynomial d

theorem P_eq_series (d : ℕ) (x : ℝ) :
    P d x = (Series.transition (d+1)).eval x := by
  rw [series_polynomial]
  simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]

open Polynomial (C X)
open Series (E unit linear multiply divTwoZ exponential)

/-- The generating function of (18.1), with `E = exp(2zX)`. The product
takes its coefficient of degree `d+1` in `z` before evaluation at `X=x`. -/
theorem generating_function (d : ℕ) (x : ℝ) :
    P d x = (multiply
      (fun a => C (1/2 : ℝ) * X * (1 + X) * multiply (E - unit) (E - unit) a)
      (exponential (divTwoZ (E - unit - linear (C 2 * X))) Series.ordinary_zero)
      (d+1)).eval x :=
  P_eq_series d x

end FiniteMath.Boundary.Expansion.Marked
end
