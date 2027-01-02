module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! # Recovering a positive exponential rate with a fixed offset -/

namespace FiniteMath.Boundary.OneSide

open Filter Topology

/-- A fixed shift in the root index leaves the rate of a geometric sequence unchanged. -/
theorem geometric_root_limit (b : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℕ => (c^t) ^ ((↑(t + b) : ℝ)⁻¹)) atTop (𝓝 c) := by
  have hz : Tendsto (fun t : ℕ => (↑(t + b) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat b))
  have hr : Tendsto (fun t : ℕ => (t : ℝ) * (↑(t + b) : ℝ)⁻¹) atTop (𝓝 1) := by
    have h := (hz.const_mul (b : ℝ)).const_sub 1
    rw [mul_zero, sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    have htb : (↑(t + b) : ℝ) ≠ 0 := by positivity
    rw [← mul_inv_cancel₀ htb, ← sub_mul, Nat.cast_add, add_sub_cancel_right]
  have h := (tendsto_const_nhds (x := c)).rpow hr (Or.inl hc.ne')
  simpa only [Real.rpow_one, Real.rpow_natCast_mul hc.le] using h

/-- Two-sided geometric bounds suffice even for a sequence with arbitrary
initial signs. Each comparison base may have its own threshold. -/
theorem root_limit (b : ℕ) {q : ℝ} (hq : 0 < q) (x : ℕ → ℝ)
    (hlo : ∀ c : ℝ, 0 < c → c < q → ∀ᶠ t : ℕ in atTop, c^t ≤ x t)
    (hhi : ∀ c : ℝ, q < c → ∀ᶠ t : ℕ in atTop, x t ≤ c^t) :
    (∀ᶠ t : ℕ in atTop, 0 < x t) ∧
      Tendsto (fun t : ℕ => (x t) ^ ((↑(t + b) : ℝ)⁻¹)) atTop (𝓝 q) := by
  obtain ⟨d, hd, hdq⟩ := exists_between hq
  have hx : ∀ᶠ t : ℕ in atTop, 0 < x t :=
    (hlo d hd hdq).mono fun t h => (pow_pos hd t).trans_le h
  refine ⟨hx, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    obtain ⟨c, h, hcq⟩ := exists_between (max_lt ha hq)
    obtain ⟨hac, hc⟩ := max_lt_iff.mp h
    filter_upwards [hlo c hc hcq,
      (geometric_root_limit b hc).eventually (lt_mem_nhds hac)] with t hl ht
    exact ht.trans_le (Real.rpow_le_rpow (pow_nonneg hc.le t) hl (by positivity))
  · intro a ha
    obtain ⟨c, hqc, hca⟩ := exists_between ha
    filter_upwards [hx, hhi c hqc,
      (geometric_root_limit b (hq.trans hqc)).eventually (gt_mem_nhds hca)] with t hp hu ht
    exact (Real.rpow_le_rpow hp.le hu (by positivity)).trans_lt ht

end FiniteMath.Boundary.OneSide
