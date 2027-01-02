module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Elementary asymptotic comparisons -/

noncomputable section
namespace FiniteMath.SecondTerm

open Filter Topology

/-- Every polynomial is eventually below every growing exponential. -/
theorem eventually_poly_le (C : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, C * ((m : ℝ) + 1) ^ k ≤ Real.exp (δ * m) := by
  have hcast : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hδ)).comp hcast
  have h₁ := h.const_mul (|C| * Real.exp δ / δ ^ k)
  rw [mul_zero] at h₁
  filter_upwards [h₁.eventually (gt_mem_nhds zero_lt_one)] with m hm
  simp only [Function.comp_apply, id] at hm
  have e₁ : Real.exp (-(δ * ((m : ℝ) + 1))) = (Real.exp (δ * m))⁻¹ * (Real.exp δ)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [e₁] at hm
  have e₂ : |C| * Real.exp δ / δ ^ k * ((δ * ((m : ℝ) + 1)) ^ k *
      ((Real.exp (δ * m))⁻¹ * (Real.exp δ)⁻¹)) =
      |C| * ((m : ℝ) + 1) ^ k / Real.exp (δ * m) := by
    rw [mul_pow]
    have : δ ^ k ≠ 0 := by positivity
    field_simp
  rw [e₂, div_lt_one (Real.exp_pos _)] at hm
  refine le_trans ?_ hm.le
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)

theorem eventually_linear_le (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, C ≤ δ * m := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C/δ)] with m hm
  rwa [div_le_iff₀' hδ] at hm

theorem log_two_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
theorem log_two_lt : Real.log 2 < (0.7 : ℝ) := by linarith [Real.log_two_lt_d9]

end FiniteMath.SecondTerm
end
