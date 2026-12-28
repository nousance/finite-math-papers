module

public import Review.ExpansionProof.MeanEstimate
public import Review.ExpansionProof.Frequency

@[expose] public section

/-! # Normalized expectation for the rectangular sample -/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

open Filter

/-- Finite form of (5.2). The explicit size conditions are independent of
the mask probability and the bias in the stated intervals. -/
theorem mean_bound_finite {m : ℕ} {c₂ c₃ lam ε ρ δ : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ ≤ c₃ / 8) (hl : 0 < lam) (hl₃ : lam ≤ c₃) (hε : 0 < ε)
    (hm : Mean.LargeEnough c₂ ε m) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hd : |δ| ≤ 1 / 4) (hd' : |δ| ≤ ε / 16) :
    (∑ x : Sample m (m + 1), weight ρ (pos ρ δ) (neg ρ δ) x *
      (if full (mat x) ∧ metricGood c₂ c₃ (mat x) ∧ MaskGood lam (mask x)
        then (Y (Real.exp (c₂ * m)) (mat x) : ℝ) / K₂ (mat x) else 0)) ≤
      Real.exp ((lam * Real.log 2 + ε) * m) := by
  exact Mean.of_frequency hc₂ hc hε hm hρ hρ' hd hd' fun _ hz _ hq hcq _ hp =>
    frequency_bound hq hcq hd hl.le hl₃ hz hp

/-- Expected number of primitive annihilators through the order cutoff,
normalized by the full parity kernel and restricted to the good event.
The dimension threshold works simultaneously for every permitted law. -/
theorem mean_bound (c₂ c₃ lam ε : ℝ)
    (hc₂ : 0 < c₂) (hc : c₂ ≤ c₃ / 8) (hl : 0 < lam) (hl₃ : lam ≤ c₃) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1 → |δ| ≤ 1 / 4 → |δ| ≤ ε / 16 →
    (∑ x : Sample m (m + 1), weight ρ (pos ρ δ) (neg ρ δ) x *
      (if full (mat x) ∧ metricGood c₂ c₃ (mat x) ∧ MaskGood lam (mask x)
        then (Y (Real.exp (c₂ * m)) (mat x) : ℝ) / K₂ (mat x) else 0)) ≤
      Real.exp ((lam * Real.log 2 + ε) * m) := by
  filter_upwards [Mean.eventually_largeEnough hc₂ hε] with m hm
  intro ρ δ hρ hρ' hd hd'
  exact mean_bound_finite hc₂ hc hl hl₃ hε hm hρ hρ' hd hd'

end FiniteMath.Boundary
end
