module

public import FiniteMath.FiniteLaw.JSSTruncation
public import FiniteMath.FiniteLaw.JSSRowMass
public import FiniteMath.FiniteLaw.JSSSmooth

@[expose] public section

/-!
# First-mask truncation in the row and graph estimates
-/

namespace JSS
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {q k n J r a b j : ℕ} [Fact q.Prime]
    {w : ι → ℝ} {A : ι → ℤ_[q]} {δ h θ U : ℝ}

/-- The first block is read at a fixed layout, with no averaging over layouts. -/
theorem truncated_row_bad_mass (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hm : (∑ i, w i ^ (k+1)) ≤ ((q : ℝ) ^ (-h)) ^ k)
    (δ : ℝ) (E : LiftOrder n r a b) :
    hitMass (rowWeight w) (fun x => ¬rowTypical E (firstTypical w q δ h) x) ≤
      badCap q k δ h a := by
  rw [rowTypical_bad_mass w hsum E (firstTypical w q δ h)]
  exact truncation_not_typical hpos hm δ a

/-- Any deterministic shift is allowed before measuring the hit probability. -/
theorem truncated_row_hits (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (A : ι → ℤ_[q]) (s : Fin n → ℤ_[q]) (E : LiftOrder n r a b)
    (V : Smooth.Blocks (G q J r) a b) (δ h : ℝ) :
    hitMass (rowWeight w) (fun x =>
      rowTypical E (firstTypical w q δ h) x ∧ rowHits E V (shiftedRow A s x)) ≤
      peakMass w A (truncatedLaw w q δ h) V :=
  rowHits_mass_le_peakMass_ite w hpos hsum A s E V (firstTypical w q δ h)

/-- Apply both moment-derived restrictions in the smoothing estimate. -/
theorem truncated_block_tail (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hk : 0 < k) (hh : 0 < h)
    (hm : (∑ i, w i ^ (k+1)) ≤ ((q : ℝ) ^ (-h)) ^ k)
    (hU : 0 < U) (hθ : 0 < θ)
    (hX : 2 * (q : ℝ)^j * firstCap q δ h a ≤ U / Fintype.card (G q J r))
    (hZ : 2 * (q : ℝ)^j * lastCap q h b ≤ (θ / 2) / U) (ρ : ℝ) :
    pr (blockExcess w A (truncatedLaw w q δ h) θ ρ : Smooth.Blocks (G q J r) a b → Prop) ≤
      Fintype.card (G q J r) * ((2 / U)^j + (16 * ρ^2 * U^2 / θ^3)^j) := by
  refine (Smooth.pr_mono (fun _ hV => blockExcess_iff_peakMass.mp hV)).trans ?_
  exact peakMass_tail hpos hsum ha (truncatedLaw_nonneg hpos)
    (truncatedLaw_le_cap w q δ h) (truncatedLaw_mass_le hpos hsum q δ h a)
    (last_block_pointwise hpos hk hh hm) hU hθ hX hZ ρ

end
end JSS
