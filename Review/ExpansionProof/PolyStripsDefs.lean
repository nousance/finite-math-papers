module

public import Review.ExpansionProof.ConverseRapid
public import Review.ExpansionProof.LocalDefs

@[expose] public section

/-! # Conditional inverse-power estimates for the fair sign law -/

namespace FiniteMath.Boundary.Converse

/-- At fixed positive deficits a,b, one support cutoff works at every
polynomial order in the two-sided bound. -/
def RapidUnbordered : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∃ s : ℕ, 2 ≤ s ∧
    Rapid ((1/2 : ℝ)^(a+b-1)) (fun t =>
      prob 0 (1/2) (1/2) (unbordered (m := t+a) (l := t+b) t s))

/-- The same bound when neither side has a bounded set realizing the
full prescribed deficit. -/
def RapidUnlocalized : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∃ s : ℕ, 2 ≤ s ∧
    Rapid ((1/2 : ℝ)^(a+b-1)) (fun t =>
      prob 0 (1/2) (1/2) (unlocalized (m := t+a) (l := t+b) t a b s))

end FiniteMath.Boundary.Converse
