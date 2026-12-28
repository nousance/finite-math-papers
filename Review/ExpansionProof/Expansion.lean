module

public import Review.ExpansionProof.ExpansionCutoff
public import Review.ExpansionProof.ExpansionPlacement
public import Review.ExpansionProof.ExpansionSequence

@[expose] public section

/-! # The finite rank expansion at the endpoint -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

/-- Theorem 2, given localization of the full deficit. Sign-only and ternary
closures are both valid when the zero mass vanishes. -/
theorem finite_expansion (h : UnlocalizedTail) : FiniteExpansion := by
  intro a b ha hb T D
  exact finite_expansion_at h (a+b-1) a b ha hb le_rfl T D

end FiniteMath.Boundary.Expansion
end
