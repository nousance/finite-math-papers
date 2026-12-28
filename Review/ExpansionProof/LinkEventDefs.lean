module

public import Review.ExpansionProof.ExpansionDefs

@[expose] public section

/-! # Rank events and occurrences on either side of a square sample -/

namespace FiniteMath.Boundary.Links

/-- Select exact row defect k when point is true and defect at least k otherwise. -/
def rankEvent (point : Bool) (k : ℕ) {m n : ℕ} (x : Sample m n) : Prop :=
  if point then (realMat x).rank + k = m else (realMat x).rank + k ≤ m

/-- A member of F occurs on the rows or on the columns. -/
def seen {n : ℕ} (F : Finset (Core.Space n)) (x : Sample n n) : Prop :=
  ∃ V ∈ F, Expansion.occurs V x ∨ Expansion.occurs V (transpose x)

end FiniteMath.Boundary.Links
