module

public import Review.NearFair.Profiles.AnalysisBasic

@[expose] public section

/-! # Transfer of a normalized limit through a relative exponential error -/

namespace NearFair.Profiles
open Filter Topology
noncomputable section

theorem tendsto_exp_neg_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  simpa only [Real.exp_mul_natCast] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))

/-- The denominator may itself tend to zero: only its eventual positivity
is used. The first-moment limit controls the normalized relative error. -/
theorem tendsto_div_of_relative_exponential_error
    {f g D : ℕ → ℝ} {C c L : ℝ} (hc : 0 < c)
    (hD : ∀ᶠ n in atTop, 0 < D n)
    (herror : ∀ᶠ n in atTop,
      |f n - g n| ≤ C * Real.exp (-c * (n : ℝ)) * g n)
    (hlimit : Tendsto (fun n => g n / D n) atTop (𝓝 L)) :
    Tendsto (fun n => f n / D n) atTop (𝓝 L) := by
  have hzero : Tendsto
      (fun n : ℕ => C * Real.exp (-c * (n : ℝ)) * (g n / D n)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_exp_neg_nat hc).const_mul C).mul hlimit
  have hdiff : Tendsto (fun n => (f n - g n) / D n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ =>
      C * Real.exp (-c * (n : ℝ)) * (g n / D n)) ?_ hzero
    filter_upwards [hD, herror] with n hn he
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right he hn.le
  have hsum := hdiff.add hlimit
  have he (n : ℕ) : (f n - g n) / D n + g n / D n = f n / D n := by ring
  simpa only [zero_add, he] using hsum

/-- Convergence to the fair bias puts a sequence in every fixed positive window. -/
theorem eventually_in_fair_window {p : ℕ → ℝ} {w : ℝ}
    (hp : Tendsto p atTop (𝓝 (1 / 2))) (hw : 0 < w) :
    ∀ᶠ n in atTop, |p n - 1 / 2| ≤ w := by
  have hzero : Tendsto (fun n => |p n - 1 / 2|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hp.sub_const (1 / 2)).abs
  exact (hzero.eventually (gt_mem_nhds hw)).mono fun _ hn => hn.le

/-- Polynomial times positive exponential normalizations are eventually positive. -/
theorem eventually_pos_scale (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ d * b ^ n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact mul_pos (pow_pos (by exact_mod_cast (by omega : 0 < n)) d) (pow_pos hb n)

end
end NearFair.Profiles
