module

public import Review.Tikhomirov.Chain
public import Review.Tikhomirov.Refinement.Main

@[expose] public section

/-!
# The theorems of the paper, without hypotheses

K. Tikhomirov, *Singularity of random Bernoulli matrices* (arXiv:1812.09016v4).
Each theorem below has as its type a statement of `Statements.lean`, and no
hypothesis. See `README.md` for the map of the proof and `DEVIATIONS.md` for
every place where the development departs from the text of the paper.
-/

namespace Tikhomirov

/-- **Proposition 4.10** (TeX 1223-1246). -/
theorem refinement_holds : Statements.refinement :=
  Refinement.refinement_holds

/-- **Theorem 4.2** (TeX 566-582). -/
theorem averaging_holds : Statements.averaging :=
  averaging_of_refinement refinement_holds

/-- **Corollary 4.3** (TeX 607-620). -/
theorem anticoncentration_holds : Statements.anticoncentration :=
  anticoncentration_of_refinement refinement_holds

/-- **Theorem B** (TeX 267-284). -/
theorem theoremB_holds : Statements.theoremB :=
  theoremB_of_refinement refinement_holds

/-- **Theorem A** (TeX 100-118): for `p ∈ (0, 1/2]` and `ε > 0` there are `n₀`
and `C` such that for `n ≥ n₀`, `s ∈ [-1, 0]` and `t > 0`,
`P{s_min(B_n(p) + s 1 1ᵀ) ≤ t/√n} ≤ (1 - p + ε)^n + C t`. -/
theorem theoremA_holds : Statements.theoremA :=
  theoremA_of_refinement refinement_holds

/-- `P{B_n(p) is singular} = (1 - p + o(1))^n` (TeX 119-123). -/
theorem singularityBernoulli_holds : Statements.singularityBernoulli :=
  singularityBernoulli_of_refinement refinement_holds

/-- `P{M_n is singular} = (1/2 + o(1))^n` for `n × n` matrices of independent
uniform signs (TeX 96-99, 124). -/
theorem singularitySigns_holds : Statements.singularitySigns :=
  singularitySigns_of_refinement refinement_holds

end Tikhomirov
