module

public import Review.ExpansionProof.Localization
public import Review.ExpansionProof.Expansion

@[expose] public section

/-! # The finite expansion at the endpoint, including the point probability -/

namespace FiniteMath.Boundary

/-- Theorem 2. The uniform parameters are chosen before the size and law. -/
theorem finite_rank_expansion : Expansion.FiniteExpansion :=
  Expansion.finite_expansion localized_deficit

#print axioms finite_rank_expansion

end FiniteMath.Boundary
