module

public import FiniteMath.FiniteLaw.JSSTruncationJoin
public import FiniteMath.FiniteLaw.JSSParams

@[expose] public section

/-!
# One choice of cutoffs for every sufficiently large width

The only distributional hypotheses are the normalized positive weights,
the original kth collision bound and an injective residue map. All hit
thresholds and the low precision are independent of the matrix width.
-/

namespace JSS
open Filter
noncomputable section

variable {ι : Type} [Fintype ι] [Nontrivial ι] {q k r B : ℕ} [Fact q.Prime]
    {w : ι → ℝ} {A : ι → ℤ_[q]} {δ h θ : ℝ}

/-- Select the quiet threshold, the low precision and both hit thresholds.
The combined charged-event estimate applies to each precision up to J. -/
theorem exists_truncation_tuning
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hk : 0 < k) (hm : (∑ i, w i ^ (k+1)) ≤ ((q : ℝ) ^ (-h)) ^ k)
    (hr : 1 ≤ r) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ < 1/8)
    (hh : 0 < h) (hh' : h ≤ 1) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ L H₀ H₁ : ℕ, 0 < L ∧
      ∀ᶠ n : ℕ in atTop, TruncationAt w A k r B L H₀ H₁ δ h θ ρ n := by
  obtain ⟨U, ρ, hU, hρ, hρ', hsmooth⟩ :=
    exists_smoothing_params (q := q) hr hB hδ hδ' hh hh' hθ hθ'
  exact ⟨ρ, hρ, hρ', exists_truncation_thresholds hpos hsum ha hk hm hr
    hδ hδ' hh hh' hθ hU hρ hsmooth⟩

/-- A version with a single real exponent in the collision bound. -/
theorem exists_truncation_tuning_rate
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (ha : Function.Injective (fun i => PadicInt.toZMod (A i)))
    (hk : 0 < k) (hm : (∑ i, w i ^ (k+1)) ≤ (q : ℝ) ^ (-(k * h)))
    (hr : 1 ≤ r) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ < 1/8)
    (hh : 0 < h) (hh' : h ≤ 1) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ L H₀ H₁ : ℕ, 0 < L ∧
      ∀ᶠ n : ℕ in atTop, TruncationAt w A k r B L H₀ H₁ δ h θ ρ n := by
  refine exists_truncation_tuning hpos hsum ha hk ?_ hr hB hδ hδ' hh hh' hθ hθ'
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg q), neg_mul, mul_comm h]
  exact hm

end
end JSS
