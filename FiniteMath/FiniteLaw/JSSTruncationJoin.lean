module

public import FiniteMath.FiniteLaw.JSSTruncationAt
public import FiniteMath.FiniteLaw.JSSBounds

@[expose] public section

/-!
# Combining numerical smoothing bounds with the charged witness bound
-/

namespace JSS
open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {q k r B n i : ℕ} [Fact q.Prime]
    {w : ι → ℝ} {A : ι → ℤ_[q]} {δ h θ U ρ : ℝ}

/-- A numerical smoothing certificate controls the actual truncated graph. -/
theorem truncated_smooth_bound (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hk : 0 < k) (hh : 0 < h)
    (hm : (∑ i, w i ^ (k+1)) ≤ ((q : ℝ) ^ (-h)) ^ k)
    (hU : 0 < U) (hθ : 0 < θ) (H : SmoothBounds q r B δ h θ U ρ n i) :
    pr (blockExcess w A (truncatedLaw w q δ h) θ ρ :
      Smooth.Blocks (G q i r) (firstLen δ r n) (midLen δ n) → Prop) ≤ 1 / (q : ℝ)^(B*n) :=
  (truncated_block_tail hpos hsum ha hk hh hm hU hθ H.first H.last ρ).trans H.tail

/-- For fixed smoothing parameters, pick the precision and hit thresholds once.
The resulting bound holds for every sufficiently large width simultaneously
at all levels in the precision chain. -/
theorem exists_truncation_thresholds [Nontrivial ι]
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hk : 0 < k) (hm : (∑ i, w i ^ (k+1)) ≤ ((q : ℝ) ^ (-h)) ^ k)
    (hr : 1 ≤ r) (hδ : 0 < δ) (hδ' : δ < 1/8) (hh : 0 < h) (hh' : h ≤ 1)
    (hθ : 0 < θ) (hU : 0 < U) (hρ : 0 < ρ)
    (hsmooth : ∀ᶠ n : ℕ in atTop, ∀ i ≤ maxLevel δ h r n,
      SmoothBounds q r B δ h θ U ρ n i) :
    ∃ L H₀ H₁ : ℕ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      TruncationAt w A k r B L H₀ H₁ δ h θ ρ n := by
  obtain ⟨L, hL, hrare⟩ := exists_rare_level (q := q) B hr hδ hδ' hh hh'
  obtain ⟨H₀, hquiet⟩ := exists_quiet_hits w A hpos hsum ha hL hρ
  obtain ⟨H₁, hcases⟩ := exists_precision_cases w A hpos hsum ha hL hρ
  refine ⟨L, H₀, H₁, hL, ?_⟩
  filter_upwards [hsmooth, hrare, eventually_lengths hδ hδ' r,
    eventually_firstLen_half hδ hδ' r,
    (tendsto_maxLevel hδ' hh hr).eventually (eventually_ge_atTop L),
    (tendsto_midLen hδ).eventually (eventually_ge_atTop (H₀ * q ^ (L*r))),
    (tendsto_midLen hδ).eventually (eventually_ge_atTop (2 * H₁))]
    with n hs hrn hlen hhalf hLJ hb hstep
  refine ⟨by omega, hlen.2, hhalf, hLJ,
    level_mul_le_width hδ hδ' hh hh' hr le_rfl, hb, hstep, hquiet, ?_, ?_, ?_⟩
  · exact hcases hLJ hstep hθ.le (truncatedLaw_nonneg hpos)
      (truncatedLaw_mass_le hpos hsum q δ h (firstLen δ r n))
  · intro i hi
    exact charged_from_blocks (truncated_smooth_bound hpos hsum ha hk hh hm hU hθ
      (hs i hi)) (hrn i hi)
  · exact fun E => truncated_row_bad_mass hpos hsum hm δ E

end
end JSS
