module

public import Review.WalkMoreProof.Laws

@[expose] public section

/-!
# The ratio of the two densities
-/

noncomputable section
namespace FiniteMath.WalkMore

open MeasureTheory Set Real Filter
open scoped Topology

variable {p : ℝ}

theorem fairDensity_nonneg (x : ℝ) : 0 ≤ fairDensity x := by
  unfold fairDensity; split <;> positivity

theorem lazyDensity_nonneg (p x : ℝ) : 0 ≤ lazyDensity p x := by
  unfold lazyDensity; split <;> positivity

theorem fairDensity_measurable : Measurable fairDensity := by
  unfold fairDensity
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

theorem lazyDensity_measurable (p : ℝ) : Measurable (lazyDensity p) := by
  unfold lazyDensity
  exact Measurable.ite measurableSet_Icc (by fun_prop) measurable_const

theorem fairDensity_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < fairDensity x := by
  rw [fairDensity, ite_eq_left ⟨h0, h1.le⟩]
  have : 0 < 1 - x^2 := by nlinarith
  positivity

theorem ratio_eq (hle : p ≤ 1/4) {x : ℝ} (hx : x ∈ Ioo (1 - 4*p) 1) :
    lazyDensity p x / fairDensity x = 1/2 * √((1 + x) / (x - (1 - 4*p))) := by
  obtain ⟨ha, h1⟩ := hx
  have h0 : 0 ≤ x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have h3 : 0 < x - (1 - 4*p) := by linarith
  have h4 : 0 < 1 + x := by linarith
  rw [lazyDensity, fairDensity, ite_eq_left ⟨ha.le, h1.le⟩, ite_eq_left ⟨h0, h1.le⟩,
    show 1 - x^2 = (1 - x) * (1 + x) by ring, sqrt_mul h2.le, sqrt_mul h2.le, sqrt_div h4.le]
  have := sqrt_pos.mpr h2
  have := sqrt_pos.mpr h3
  have := sqrt_pos.mpr h4
  have := pi_pos
  field_simp

theorem ratio_anti (hle : p ≤ 1/4) :
    StrictAntiOn (fun x => lazyDensity p x / fairDensity x) (Ioo (1 - 4*p) 1) := by
  intro x hx y hy hxy
  simp only [ratio_eq hle hx, ratio_eq hle hy]
  refine mul_lt_mul_of_pos_left (sqrt_lt_sqrt ?_ ?_) (by norm_num)
  · exact div_nonneg (by linarith [hy.1]) (by linarith [hy.1])
  · rw [div_lt_div_iff₀ (by linarith [hy.1]) (by linarith [hx.1])]
    nlinarith [mul_pos (sub_pos.mpr hxy) (by linarith : (0:ℝ) < 1 + (1 - 4*p))]

theorem half_root (hp : 0 < p) : 1/2 * √((1 + 1) / (1 - (1 - 4*p))) = 1 / √(8*p) := by
  rw [show (1 + 1) / (1 - (1 - 4*p)) = 2^2 / (8*p) by field_simp; ring,
    sqrt_div (by positivity), sqrt_sq (by norm_num)]
  ring

theorem ratio_limit (hp : 0 < p) (hle : p ≤ 1/4) :
    Tendsto (fun x => lazyDensity p x / fairDensity x) (𝓝[<] 1) (𝓝 (1 / √(8*p))) := by
  have hc : ContinuousAt (fun x => 1/2 * √((1 + x) / (x - (1 - 4*p)))) 1 := by
    have : (1:ℝ) - (1 - 4*p) ≠ 0 := by linarith
    fun_prop (disch := assumption)
  have h := hc.tendsto
  rw [half_root hp] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - 4*p < 1)] with x hx
  exact (ratio_eq hle hx).symm

theorem ratio_gt (hp : 0 < p) (hle : p ≤ 1/4) {x : ℝ} (hx : x ∈ Ioo (1 - 4*p) 1) :
    1 / √(8*p) < lazyDensity p x / fairDensity x := by
  rw [ratio_eq hle hx, ← half_root hp]
  refine mul_lt_mul_of_pos_left (sqrt_lt_sqrt (div_nonneg (by norm_num) (by linarith)) ?_)
    (by norm_num)
  rw [div_lt_div_iff₀ (by linarith) (by linarith [hx.1])]
  nlinarith [mul_pos (sub_pos.mpr hx.2) (by linarith : 0 < 1 - 2*p)]

theorem below (p : ℝ) {D x : ℝ} (hD : 0 ≤ D) (hx : x < 1 - 4*p) :
    lazyDensity p x - D * fairDensity x ≤ 0 := by
  rw [lazyDensity, ite_eq_right (fun h => hx.not_ge h.1), zero_sub]
  exact neg_nonpos.mpr (mul_nonneg hD (fairDensity_nonneg x))

theorem above (hp : 0 < p) (hle : p ≤ 1/4) {D x : ℝ} (hD : D ≤ 1 / √(8*p))
    (hx : x ∈ Ioo (1 - 4*p) 1) : 0 < lazyDensity p x - D * fairDensity x := by
  have hf := fairDensity_pos (by linarith [hx.1] : 0 ≤ x) hx.2
  exact sub_pos.mpr ((lt_div_iff₀ hf).mp (hD.trans_lt (ratio_gt hp hle hx)))

end FiniteMath.WalkMore
