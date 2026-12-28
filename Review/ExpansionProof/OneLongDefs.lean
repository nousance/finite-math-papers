module

public import Review.ExpansionProof.TwoSideBridge

@[expose] public section

/-! # Rank failure witnessed by a long left relation -/

namespace FiniteMath.Boundary.OneSide

open scoped Matrix

variable {m l : ℕ}

/-- This is a joint event. Other left relations may have arbitrarily short support. -/
def longEvent (t s : ℕ) (x : Sample m l) : Prop :=
  (realMat x).rank ≤ t ∧ ∃ u : Fin m → ℝ, u ᵥ* realMat x = 0 ∧ s < twoSupport u

end FiniteMath.Boundary.OneSide
