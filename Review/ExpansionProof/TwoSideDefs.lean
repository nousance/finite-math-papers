module

public import Review.ExpansionProof.LocalDefs

@[expose] public section

/-! # A strict bound after excluding short relations on both sides -/

namespace FiniteMath.Boundary

open Filter

/-- The square gap extends to arbitrary fixed positive row and column deficits.
The support cutoff is chosen before the dimensions and the entry law. -/
def TwoSideGap : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ T : ℝ, 0 ≤ T →
  ∃ s : ℕ, ∃ c ρ₀ : ℝ, 2 ≤ s ∧ 0 < c ∧ c < (1/2 : ℝ)^(a+b-1) ∧ 0 < ρ₀ ∧
  ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (t : ℝ)*δ^2 ≤ T →
    prob ρ (pos ρ δ) (neg ρ δ) (unbordered (m := t+a) (l := t+b) t s) ≤ c^t

end FiniteMath.Boundary
