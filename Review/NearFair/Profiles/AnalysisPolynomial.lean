module

public import Review.NearFair.Profiles.AnalysisBasic

@[expose] public section

namespace NearFair.Profiles
open Filter Topology Asymptotics
noncomputable section

theorem tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 1) := by
  have he : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact pow_ne_zero _ (by exact_mod_cast (by omega : n ≠ 0))
  exact (isEquivalent_iff_tendsto_one he).mp (isEquivalent_descFactorial k)

theorem tendsto_choose_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) / (n : ℝ) ^ k)
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have hh := (isEquivalent_choose k).div
    (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ k) (l := atTop))
  apply hh.tendsto_nhds_iff.mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  dsimp
  field_simp

theorem tendsto_nat_sub_div (r : ℕ) :
    Tendsto (fun n : ℕ => ((n - r : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hh := (tendsto_nat_inv.const_mul (r : ℝ)).const_sub 1
  have he : (fun n : ℕ => 1 - (r : ℝ) * (n : ℝ)⁻¹) =ᶠ[atTop]
      (fun n : ℕ => ((n - r : ℕ) : ℝ) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop (r + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Nat.cast_sub (by omega : r ≤ n)]
    field_simp
  simpa using hh.congr' he

theorem tendsto_shifted_descFactorial_div_pow (r k : ℕ) :
    Tendsto (fun n : ℕ => ((n - r).descFactorial k : ℝ) / (n : ℝ) ^ k)
      atTop (𝓝 1) := by
  have hh := ((tendsto_descFactorial_div_pow k).comp (tendsto_sub_atTop_nat r)).mul
    ((tendsto_nat_sub_div r).pow k)
  have he :
      (fun n : ℕ => (((n - r).descFactorial k : ℝ) / ((n - r : ℕ) : ℝ) ^ k) *
        (((n - r : ℕ) : ℝ) / (n : ℝ)) ^ k) =ᶠ[atTop]
      (fun n : ℕ => ((n - r).descFactorial k : ℝ) / (n : ℝ) ^ k) := by
    filter_upwards [eventually_ge_atTop (r + 1)] with n hn
    have hnr : ((n - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - r ≠ 0)
    rw [div_pow]
    field_simp
  simpa using hh.congr' he

theorem tendsto_shifted_choose_div_pow (r k : ℕ) :
    Tendsto (fun n : ℕ => ((n - r).choose k : ℝ) / (n : ℝ) ^ k)
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have hh := ((tendsto_choose_div_pow k).comp (tendsto_sub_atTop_nat r)).mul
    ((tendsto_nat_sub_div r).pow k)
  have he :
      (fun n : ℕ => (((n - r).choose k : ℝ) / ((n - r : ℕ) : ℝ) ^ k) *
        (((n - r : ℕ) : ℝ) / (n : ℝ)) ^ k) =ᶠ[atTop]
      (fun n : ℕ => ((n - r).choose k : ℝ) / (n : ℝ) ^ k) := by
    filter_upwards [eventually_ge_atTop (r + 1)] with n hn
    have hnr : ((n - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - r ≠ 0)
    rw [div_pow]
    field_simp
  simpa using hh.congr' he

theorem tendsto_rpow_ratio_zero {a b : ℝ} (hab : a < b) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a / (n : ℝ) ^ b) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  simp only [Function.comp_apply]
  rw [show -(b - a) = a - b by ring, Real.rpow_sub hn0]

/-- Increasing the real power used to normalize a convergent sequence kills it. -/
theorem tendsto_div_rpow_zero_of_lt {f : ℕ → ℝ} {A B L : ℝ}
    (hAB : A < B)
    (hf : Tendsto (fun n : ℕ => f n / (n : ℝ) ^ A) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => f n / (n : ℝ) ^ B) atTop (𝓝 0) := by
  have hh := hf.mul (tendsto_rpow_ratio_zero hAB)
  apply (show Tendsto (fun n : ℕ => (f n / (n : ℝ) ^ A) *
      ((n : ℝ) ^ A / (n : ℝ) ^ B)) atTop (𝓝 0) from by simpa only [mul_zero] using hh).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA : (n : ℝ) ^ A ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hnpos A)
  field_simp

theorem tendsto_pow_ratio_zero {a b : ℕ} (hab : a < b) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a / (n : ℝ) ^ b) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    tendsto_rpow_ratio_zero (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast hab)

/-- Any polynomial factor times a strictly decaying exponential tends to zero. -/
theorem tendsto_pow_mul_exp_neg (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ d * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_natCast] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) c hc).comp
      tendsto_natCast_atTop_atTop

end
end NearFair.Profiles
