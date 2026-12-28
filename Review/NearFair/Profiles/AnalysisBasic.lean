module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

@[expose] public section

namespace NearFair.Profiles
open Filter Topology
noncomputable section

theorem tendsto_nat_inv :
    Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- A convergent sequence after multiplication by n tends to zero before that multiplication. -/
theorem tendsto_zero_of_nat_mul {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * f n) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 0) := by
  have hh := h.mul tendsto_nat_inv
  have he : (fun n : ℕ => ((n : ℝ) * f n) * (n : ℝ)⁻¹) =ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  simpa only [mul_zero] using hh.congr' he

theorem tendsto_sq_zero {δ : ℕ → ℝ} {t : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => δ n ^ 2) atTop (𝓝 0) :=
  tendsto_zero_of_nat_mul h

theorem tendsto_delta_zero {δ : ℕ → ℝ} {t : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    Tendsto δ atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ => |δ n|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using (tendsto_sq_zero h).sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using ha)

theorem tendsto_nat_mul_fourth {δ : ℕ → ℝ} {t : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 4) atTop (𝓝 0) := by
  have hh := h.mul (tendsto_sq_zero h)
  have he (n : ℕ) : ((n : ℝ) * δ n ^ 2) * δ n ^ 2 = (n : ℝ) * δ n ^ 4 := by ring
  simpa only [mul_zero, he] using hh

theorem eventually_abs_delta_le {δ : ℕ → ℝ} {t w : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 t)) (hw : 0 < w) :
    ∀ᶠ n in atTop, |δ n| ≤ w := by
  have hh := (tendsto_delta_zero h).abs.eventually (gt_mem_nhds (by simpa only [abs_zero] using hw))
  exact hh.mono fun _ hn => le_of_lt hn

/-- The variable-base exponential limit; positivity is automatic from the hypothesis. -/
theorem tendsto_pow_of_nat_mul_sub_one {u : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * (u n - 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => u n ^ n) atTop (𝓝 (Real.exp L)) := by
  have he (n : ℕ) : 1 + (u n - 1) = u n := by ring
  simpa only [he] using Real.tendsto_one_add_pow_exp_of_tendsto h

/-- The explicit quadratic logarithm remainder, including x = 0. -/
theorem abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := -x) (by simpa only [abs_neg] using lt_of_le_of_lt hx (by norm_num : (1 / 2 : ℝ) < 1)) 1
  have hden : 0 < 1 - |x| := by linarith
  have hden' : (1 : ℝ) / 2 ≤ 1 - |x| := by linarith
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  have h' : |Real.log (1 + x) - x| ≤ x ^ 2 / (1 - |x|) := by
    simpa [Finset.sum_range_succ, sub_eq_add_neg, add_comm, hsq] using h
  apply h'.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]

end
end NearFair.Profiles
