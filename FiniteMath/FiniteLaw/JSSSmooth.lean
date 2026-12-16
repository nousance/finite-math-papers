module

public import FiniteMath.FiniteLaw.JSSPeak
public import FiniteMath.FiniteLaw.JSSMasks
public import FiniteMath.FiniteLaw.JSSTails

@[expose] public section

/-!
# The three-block estimate for a finite alphabet

This is the finite smoothing step of the dense bound. The two cutoff
inequalities constrain only the largest retained atom of the first mask
and the largest product atom of the final mask. No concentration estimate
or assumption about selected kernel vectors enters this theorem.
-/

noncomputable section
namespace JSS
open Finset
open scoped BigOperators Classical

variable {q J r m b j : ℕ} [Fact q.Prime] {ι : Type} [Fintype ι]

/-- The two successive convolutions are exactly the direct triple sum. -/
theorem blockMass_density (w : ι → ℝ) (a : ι → ℤ_[q]) (μ : (Fin m → ι) → ℝ)
    (V : Smooth.Blocks (G q J r) m b) (z : G q J r) :
    Weighted.smear (maskWeight w) (maskSum a V.2.2)
      (Weighted.smear (maskWeight w) (maskSum a V.2.1)
        (Weighted.density μ (maskSum a V.1))) z =
    Fintype.card (G q J r) * blockMass w a μ V z := by
  rw [Weighted.smear_density, Weighted.smear_density]
  simp only [Weighted.density, hitMass, Fintype.sum_prod_type, blockMass]

variable {w : ι → ℝ} {a : ι → ℤ_[q]} {μ : (Fin m → ι) → ℝ} {U ε M N : ℝ}

/-- The graph is sampled uniformly. The first law μ need only have mass
at most one. The other two laws use independent letters of weights w. -/
theorem weighted_three_block (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (ha : Function.Injective (fun x => PadicInt.toZMod (a x)))
    (hμ : ∀ x, 0 ≤ μ x) (hM : ∀ x, μ x ≤ M) (hmass : ∑ x, μ x ≤ 1)
    (hN : ∀ x : Fin b → ι, maskWeight w x ≤ N)
    (hU : 0 < U) (hε : 0 < ε)
    (hX : 2 * (q : ℝ)^j * M ≤ U / Fintype.card (G q J r))
    (hZ : 2 * (q : ℝ)^j * N ≤ ε / U) (ρ : ℝ) :
    pr (blockExcess w a μ (2 * ε) ρ : Smooth.Blocks (G q J r) m b → Prop) ≤
      Fintype.card (G q J r) * ((2 / U)^j + (2 * ρ^2 * U^2 / ε^3)^j) := by
  have hw : ∀ x : Fin b → ι, 0 ≤ maskWeight w x :=
    maskWeight_nonneg fun x => (hpos x).le
  have hs := maskWeight_sum hsum b
  have hV : Weighted.Tail j (U / Fintype.card (G q J r)) μ
      (maskSum a : (Fin m → G q J r) → _) :=
    fun D => mask_tail ha hμ hM hmass D (div_pos hU (by positivity)) hX
  have hT : Weighted.Tail j (ε / U) (maskWeight w)
      (maskSum a : (Fin b → G q J r) → _) :=
    fun D => mask_tail ha hw hN hs.le D (div_pos hε hU) hZ
  have hq (v : Fin b → G q J r) (hv : Quiet w a ρ v) (χ : AddChar (G q J r) ℂ)
      (hχ : χ ≠ 0) : ‖∑ x, (maskWeight w x : ℂ) * χ (maskSum a v x)‖ ≤ ρ := by
    rw [mask_spectrum]
    exact hv χ hχ
  refine (Smooth.pr_mono ?_).trans (Weighted.three_block hμ hmass hw hs hw hs hU hε
    hV hT (maskSum a) (Quiet w a ρ) hq)
  rintro V ⟨hv, z, hz⟩
  refine ⟨hv, z, ?_⟩
  rw [blockMass_density w a μ V]
  exact hz

/-- Equivalent form in the threshold θ and maximum retained mass. -/
theorem peakMass_tail {θ : ℝ} (hpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (ha : Function.Injective (fun x => PadicInt.toZMod (a x)))
    (hμ : ∀ x, 0 ≤ μ x) (hM : ∀ x, μ x ≤ M) (hmass : ∑ x, μ x ≤ 1)
    (hN : ∀ x : Fin b → ι, maskWeight w x ≤ N)
    (hU : 0 < U) (hθ : 0 < θ)
    (hX : 2 * (q : ℝ)^j * M ≤ U / Fintype.card (G q J r))
    (hZ : 2 * (q : ℝ)^j * N ≤ (θ / 2) / U) (ρ : ℝ) :
    pr (fun V : Smooth.Blocks (G q J r) m b =>
      Quiet w a ρ V.2.1 ∧ 1 + θ < Fintype.card (G q J r) * peakMass w a μ V) ≤
      Fintype.card (G q J r) * ((2 / U)^j + (16 * ρ^2 * U^2 / θ^3)^j) := by
  have h := weighted_three_block hpos hsum ha hμ hM hmass hN hU (half_pos hθ) hX hZ ρ
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    show 2 * ρ^2 * U^2 / (θ / 2)^3 = 16 * ρ^2 * U^2 / θ^3 by ring] at h
  exact (Smooth.pr_mono fun _ hx => blockExcess_iff_peakMass.mpr hx).trans h

end JSS
