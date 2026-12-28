module

public import Review.ExpansionProof.Singularity
public import Review.ExpansionProof.TwoSide
public import Review.ExpansionProof.LocalProb

@[expose] public section

/-! # Uniform localization of the full deficit, on either side -/

namespace FiniteMath.Boundary

theorem two_side_bound : TwoSideGap := two_side_gap square_gap

theorem localized_deficit : UnlocalizedTail := localization_of_strict two_side_bound

#print axioms two_side_bound
#print axioms localized_deficit

end FiniteMath.Boundary
