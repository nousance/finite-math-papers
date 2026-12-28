module

public import Review.ExpansionProof.Coarse
public import Review.ExpansionProof.TwoSide
public import Review.ExpansionProof.TwoSideRelaxDefs

@[expose] public section

/-!
# The two-sided estimate without the strict square gap

The crude square bound allows every base above one half. For any slack
factor R above one choose that base below R/2, then choose the strip base
close enough to one half to keep the combined cost below the target.
-/

noncomputable section
namespace FiniteMath.Boundary

open Filter

/-- The unbordered estimate at any factor R > 1 above the cutoff.
This proof uses only the coarse rank bound for its square event. -/
theorem two_side_relax (R : ℝ) (hR : 1 < R) : TwoSideRelax R := by
  intro a b ha hb T hT
  have hR₀ : 0 < R := zero_lt_one.trans hR
  obtain ⟨γ, hγ, hγ'⟩ := exists_between (by linarith : (1/2 : ℝ) < (1/2)*R)
  have hγ₀ : 0 < γ := by linarith
  obtain ⟨β, hβ, hβ', hgap⟩ :=
    TwoSide.exists_strip_base ((div_lt_iff₀ hR₀).mpr hγ') ((a-1)+(b-1))
  rw [div_mul_eq_mul_div, div_lt_iff₀ hR₀, mul_comm _ R,
    show (a-1)+(b-1)+1 = a+b-1 by omega] at hgap
  obtain ⟨w, hw, hsq⟩ := rank_failure_base (2*T) γ hγ
  refine TwoSide.transfer_uniform ha hb hT hγ₀ hβ hβ' hgap (lt_min hw zero_lt_one) ?_
  filter_upwards [hsq, Square.eventually_bias_small (2*T)] with n hn hd ρ δ hρ hρ' hδ
  obtain ⟨hr, hr'⟩ := le_min_iff.mp hρ'
  have hsmall := hd δ hδ
  exact (prob_mono hρ (pos_nonneg hr' hsmall) (neg_nonneg hr' hsmall)
    (fun _ h => h.1)).trans (hn ρ δ hρ hr hδ)

end FiniteMath.Boundary
end
