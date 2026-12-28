module

public import Review.NearFair.Profiles.AnalysisBasic

@[expose] public section

namespace NearFair.Profiles
open Filter Topology
noncomputable section

/-- The logarithm error is negligible even when the linear exponent diverges. -/
theorem tendsto_nat_mul_log_error {z : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 0))
    (hz2 : Tendsto (fun n : ℕ => (n : ℝ) * z n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.log (1 + z n) - z n)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun n : ℕ => 2 * ((n : ℝ) * z n ^ 2))
  · have he : ∀ᶠ n in atTop, |z n| ≤ (1 : ℝ) / 2 := by
      have hh := hz.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))
      exact hh.mono fun _ hn => le_of_lt hn
    filter_upwards [he] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      (n : ℝ) * |Real.log (1 + z n) - z n| ≤ (n : ℝ) * (2 * z n ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le hn) (Nat.cast_nonneg n)
      _ = 2 * ((n : ℝ) * z n ^ 2) := by ring
  · simpa only [mul_zero] using hz2.const_mul 2

/-- A centered exponent limit for a variable base.  The centering sequence may diverge. -/
theorem tendsto_pow_div_exp {z y : ℕ → ℝ} {L : ℝ}
    (hz : Tendsto z atTop (𝓝 0))
    (hz2 : Tendsto (fun n : ℕ => (n : ℝ) * z n ^ 2) atTop (𝓝 0))
    (hcenter : Tendsto (fun n : ℕ => (n : ℝ) * z n - y n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (1 + z n) ^ n / Real.exp (y n)) atTop (𝓝 (Real.exp L)) := by
  have hlog : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 + z n) - y n)
      atTop (𝓝 L) := by
    have h := (tendsto_nat_mul_log_error hz hz2).add hcenter
    have he (n : ℕ) :
        (n : ℝ) * (Real.log (1 + z n) - z n) + ((n : ℝ) * z n - y n) =
          (n : ℝ) * Real.log (1 + z n) - y n := by ring
    simpa only [zero_add, he] using h
  have hpos : ∀ᶠ n in atTop, 0 < 1 + z n := by
    have hh := hz.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    exact hh.mono fun n hn => by linarith
  apply ((Real.continuous_exp.tendsto L).comp hlog).congr'
  filter_upwards [hpos] with n hn
  simp only [Function.comp_apply]
  rw [Real.exp_sub, mul_comm (n : ℝ), Real.exp_mul_natCast, Real.exp_log hn]

/-- Centering by a multiple of `log n` is division by a real power of `n`. -/
theorem tendsto_pow_div_rpow {z : ℕ → ℝ} {B L : ℝ}
    (hz : Tendsto z atTop (𝓝 0))
    (hz2 : Tendsto (fun n : ℕ => (n : ℝ) * z n ^ 2) atTop (𝓝 0))
    (hcenter : Tendsto (fun n : ℕ => (n : ℝ) * z n - B * Real.log (n : ℝ))
      atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (1 + z n) ^ n / (n : ℝ) ^ B) atTop (𝓝 (Real.exp L)) := by
  apply (tendsto_pow_div_exp hz hz2 hcenter).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.rpow_def_of_pos hn0, mul_comm (Real.log (n : ℝ)) B]

end
end NearFair.Profiles
