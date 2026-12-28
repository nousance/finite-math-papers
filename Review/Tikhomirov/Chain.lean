module

public import Review.Tikhomirov.Theorem42.Full
public import Review.Tikhomirov.Corollary43.Main
public import Review.Tikhomirov.Consequences.TheoremB
public import Review.Tikhomirov.Consequences.Singular
public import Review.Tikhomirov.TheoremA.Main

@[expose] public section

/-!
# Everything from Proposition 4.10

Composition of the pieces proved so far: Theorem 4.2, Corollary 4.3, Theorem B,
Theorem A and the two singularity statements follow from Proposition 4.10
(`Statements.refinement`), which is the only remaining hypothesis.
-/

namespace Tikhomirov

/-- Theorem 4.2 from Proposition 4.10. -/
theorem averaging_of_refinement (h : Statements.refinement) : Statements.averaging :=
  Theorem42.averaging_of_refinement h

/-- Corollary 4.3 from Proposition 4.10. -/
theorem anticoncentration_of_refinement (h : Statements.refinement) :
    Statements.anticoncentration :=
  Corollary43.anticoncentration_of_averaging (Theorem42.averaging_of_refinement h)

/-- Theorem B from Proposition 4.10. -/
theorem theoremB_of_refinement (h : Statements.refinement) : Statements.theoremB :=
  Consequences.theoremB_of_anticoncentration (anticoncentration_of_refinement h)

/-- Theorem A from Proposition 4.10. -/
theorem theoremA_of_refinement (h : Statements.refinement) : Statements.theoremA :=
  TheoremA.theoremA_of_statement (anticoncentration_of_refinement h)

/-- `P{B_n(p) is singular} = (1 - p + o(1))^n`, from Proposition 4.10. -/
theorem singularityBernoulli_of_refinement (h : Statements.refinement) :
    Statements.singularityBernoulli :=
  Consequences.singularityBernoulli_of_theoremA (theoremA_of_refinement h)

/-- `P{M_n is singular} = (1/2 + o(1))^n` for sign matrices, from Proposition 4.10. -/
theorem singularitySigns_of_refinement (h : Statements.refinement) :
    Statements.singularitySigns :=
  Consequences.singularitySigns_of_theoremA (theoremA_of_refinement h)

end Tikhomirov
