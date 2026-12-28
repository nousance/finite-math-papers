module

public import Review.Tikhomirov.Defs

@[expose] public section

/-!
# The form of the Lévy–Kolmogorov–Rogozin inequality that the paper uses

Lemma 3.1 of the paper (`Statements.lkr`) is stated for arbitrary independent
random variables, but every application in the paper (Lemma 4.4, Lemma 5.1 and
the claim of TeX 403-407) is to a sum `∑ b_i a_i` of independent Bernoulli(`p`)
variables with real coefficients. `lkrBernoulli` is that case, in a form with a
single radius: the coefficient `a_i` contributes `min(|a_i|, R)²`. A
definition asserts nothing; see `README.md` for what is proved.

The form with varying radii `r_i` (`0 < r_i`, `2 r_i < |a_i|`, `r_i ≤ R`)
follows from it because `r_i ≤ min(|a_i|, R)`.
-/

namespace Tikhomirov.Statements

open Finset

noncomputable section

/-- **Lévy–Kolmogorov–Rogozin for weighted Bernoulli sums.** There is a
universal `C > 0` such that for `p ∈ (0, 1)`, real `a₁, …, a_m` and `R > 0`,
`L(∑ b_i a_i, R) · √(min(p, 1-p) · ∑ min(|a_i|, R)²) ≤ C R`. -/
def lkrBernoulli : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℝ) (m : ℕ) (a : Fin m → ℝ) (R : ℝ), 0 < p → p < 1 → 0 < R →
      bernLevy p a R * Real.sqrt (min p (1 - p) * ∑ i, min |a i| R ^ 2) ≤ C * R

end

end Tikhomirov.Statements
