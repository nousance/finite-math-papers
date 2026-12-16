module

public import FiniteMath.FiniteLaw.JSSClient

@[expose] public section

/-!
# Logarithmic form of the fixed-corank limit

Standalone consequence of the independent client. Positivity of the
limiting base follows from the collision probability. In particular,
the logarithms below have positive arguments for all large dimensions.
-/

noncomputable section
open MeasureTheory Filter Finset
open scoped Classical Topology
namespace JSSClient

theorem collision_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (hf : FiniteLaw μ) (k : ℕ) :
    0 < collision μ k := by
  obtain ⟨S,hpos,hs⟩ := enumerate hf
  have ha : Function.Injective (fun i : ↥S => i.val) := Subtype.val_injective
  have : Nonempty ↥S := by
    by_contra! he
    simp at hs
  rw [collision_moment ha hs]
  exact sum_pos (fun i _ => pow_pos (hpos i) _) univ_nonempty

theorem tail_eventually_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hf : FiniteLaw μ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, 0 < tail μ n k := by
  have hp : 0 < max (μ.real {0} ^ k) (collision μ k) :=
    (collision_pos hf k).trans_le (le_max_right _ _)
  filter_upwards [(iid_limit μ hf k hk).eventually (lt_mem_nhds hp),
    eventually_gt_atTop 0] with n hn hn'
  have ht : 0 ≤ tail μ n k := ENNReal.toReal_nonneg
  refine ht.lt_of_ne fun he => ?_
  change 0 < tail μ n k ^ (n : ℝ)⁻¹ at hn
  rw [← he, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn'.ne'))] at hn
  exact lt_irrefl _ hn

theorem iid_log_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hf : FiniteLaw μ) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => Real.log (tail μ n k) / (n : ℝ)) atTop
      (𝓝 (Real.log (max (μ.real {0} ^ k) (collision μ k)))) := by
  have hp : 0 < max (μ.real {0} ^ k) (collision μ k) :=
    (collision_pos hf k).trans_le (le_max_right _ _)
  apply ((iid_limit μ hf k hk).log hp.ne').congr'
  filter_upwards [tail_eventually_pos hf hk] with n hn
  rw [Real.log_rpow hn, div_eq_mul_inv, mul_comm]

theorem variable_log_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : Ω → ℝ) (hξ : Measurable ξ)
    (hfin : ∃ S : Finset ℝ, ∀ᵐ ω ∂P, ξ ω ∈ S) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => Real.log (matrixProbability P ξ n k) / (n : ℝ)) atTop
      (𝓝 (Real.log (max (P.real {ω | ξ ω = 0} ^ k) (equalProbability P ξ k)))) := by
  have hf := law_finite hξ hfin
  have hz : (P.map ξ).real {0} = P.real {ω | ξ ω = 0} :=
    congrArg ENNReal.toReal (Measure.map_apply hξ (measurableSet_singleton 0))
  rw [← hz, (sampled_probabilities hξ hf 0 k).2]
  exact (iid_log_limit (P.map ξ) hf k hk).congr fun n => by rw [(sampled_probabilities hξ hf n k).1]

end JSSClient
