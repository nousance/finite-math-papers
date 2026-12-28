module

public import Review.ExpansionProof.LiftDefs
public import Mathlib.Combinatorics.Enumerative.Stirling

@[expose] public section

/-! # The six terms in the signed lift formula of Proposition 12 -/

namespace FiniteMath.Boundary.Expansion.Lift

/-- Lifts of `u` cores on `s` active labels, each of reduced defect `r`.
The formula is used when the ambient defect `d` does not exceed `m`. -/
def term (m d r s u : ℕ) : ℕ :=
  if r ≤ d then
    2 ^ (d - r) * Nat.stirlingSecond m (m - d + r) * ((m - d + r).choose s * u)
  else 0

/-- The six rows in their order in Proposition 12. -/
def sixRows (m d : ℕ) : ℕ :=
  term m d 1 5 80 + term m d 2 6 1440 + term m d 3 7 13440 + term m d 4 8 26880 +
    term m d 2 8 26880 + term m d 3 8 161280

end FiniteMath.Boundary.Expansion.Lift
