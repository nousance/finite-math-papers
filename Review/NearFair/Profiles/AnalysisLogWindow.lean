module

public import Review.NearFair.Profiles.AnalysisPowers

@[expose] public section

namespace NearFair.Profiles
open Filter Topology
noncomputable section

theorem tendsto_log_nat_div_nat :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem tendsto_log_sq_nat_div_nat :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  simpa [Function.comp_def] using hh.comp tendsto_natCast_atTop_atTop

/-- A logarithmic crossover stays in every fixed bias window. -/
theorem tendsto_delta_zero_of_log_window {δ : ℕ → ℝ} {b x : ℝ}
    (h : Tendsto (fun n : ℕ => 4 * (n : ℝ) * δ n ^ 2 - b * Real.log (n : ℝ))
      atTop (𝓝 x)) :
    Tendsto δ atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => δ n ^ 2) atTop (𝓝 0) := by
    have hh := ((h.mul tendsto_nat_inv).add (tendsto_log_nat_div_nat.const_mul b)).div_const 4
    have he :
        (fun n : ℕ => ((4 * (n : ℝ) * δ n ^ 2 - b * Real.log (n : ℝ)) * (n : ℝ)⁻¹ +
          b * (Real.log (n : ℝ) / (n : ℝ))) / 4) =ᶠ[atTop] (fun n : ℕ => δ n ^ 2) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0]
      ring
    simpa using hh.congr' he
  have ha : Tendsto (fun n : ℕ => |δ n|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using ha)

/-- The quartic error vanishes throughout the logarithmic crossover. -/
theorem tendsto_nat_mul_fourth_of_log_window {δ : ℕ → ℝ} {b x : ℝ}
    (h : Tendsto (fun n : ℕ => 4 * (n : ℝ) * δ n ^ 2 - b * Real.log (n : ℝ))
      atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 4) atTop (𝓝 0) := by
  have hh := ((((h.pow 2).mul tendsto_nat_inv).add
      ((h.mul tendsto_log_nat_div_nat).const_mul (2 * b))).add
      (tendsto_log_sq_nat_div_nat.const_mul (b ^ 2))).div_const 16
  have he :
      (fun n : ℕ =>
        (((4 * (n : ℝ) * δ n ^ 2 - b * Real.log (n : ℝ)) ^ 2 * (n : ℝ)⁻¹ +
          2 * b * ((4 * (n : ℝ) * δ n ^ 2 - b * Real.log (n : ℝ)) *
            (Real.log (n : ℝ) / (n : ℝ)))) +
          b ^ 2 * (Real.log (n : ℝ) ^ 2 / (n : ℝ))) / 16) =ᶠ[atTop]
      (fun n : ℕ => (n : ℝ) * δ n ^ 4) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn0]
    ring
  simpa using hh.congr' he

end
end NearFair.Profiles
