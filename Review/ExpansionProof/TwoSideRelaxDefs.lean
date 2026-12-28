module

public import Review.ExpansionProof.LocalDefs

@[expose] public section

/-! # The two-sided estimate with slack in the exponential base -/

namespace FiniteMath.Boundary

open Filter

/-- At R > 1 the allowed base exceeds the cutoff. This version will be
used at a deeper deficit without the strict pair-free square estimate. -/
def TwoSideRelax (R : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ T : ℝ, 0 ≤ T →
  ∃ s : ℕ, ∃ c ρ₀ : ℝ, 2 ≤ s ∧ 0 < c ∧ c < R*(1/2 : ℝ)^(a+b-1) ∧ 0 < ρ₀ ∧
  ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (t : ℝ)*δ^2 ≤ T →
    prob ρ (pos ρ δ) (neg ρ δ) (unbordered (m := t+a) (l := t+b) t s) ≤ c^t

end FiniteMath.Boundary
