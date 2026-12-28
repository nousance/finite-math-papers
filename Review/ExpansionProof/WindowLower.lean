module

public import Review.ExpansionProof.WindowLowerLeaders
public import Review.ExpansionProof.Marked

@[expose] public section

/-! # The uniform lower bound in Theorem 14 -/

namespace FiniteMath.Boundary.Expansion.Window

/-- Every leading support and gain is represented among the positive
summands of the main term, with a common constant and density window. -/
theorem lower : Lower :=
  LowerBound.of_counts fun _ _ hd hs hs' => Marked.count_pos hd hs hs'

end FiniteMath.Boundary.Expansion.Window
