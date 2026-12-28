module

public import Review.ExpansionProof.Model

@[expose] public section

/-! # Uniform large-exponent target for a rectangle with one additional column -/

namespace FiniteMath.Boundary

open Filter

/-- The bound holds beyond one cutoff for all entry laws in the indicated window.
The width and exponent in the conclusion can depend on both input constants. -/
def SmithTail : Prop :=
  ∀ (T κ : ℝ), 0 < κ → ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧
    ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (m : ℝ) * δ^2 ≤ T →
      prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) => largeExponent κ (mat x)) ≤
        Real.exp (-(c*m))

end FiniteMath.Boundary
