module

public import Review.NearFair.Analytic.OneSidedFrame

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Tikhomirov
open _root_.NearFair

theorem one_frame_three_base_le {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 501 / 1000) :
    h ^ ((3 : ℝ) - 1 / 10) ≤ (27 : ℝ) / 200 := by
  apply le_of_pow_le_pow_left₀ (by decide : (10 : ℕ) ≠ 0) (by norm_num)
  rw [← Real.rpow_mul_natCast hh0]
  norm_num
  exact (pow_le_pow_left₀ hh0 hh1 29).trans (by norm_num)

theorem one_frame_three_power_le (n : ℕ) {p : ℝ} (hp : |p - 1 / 2| ≤ 1 / 1000) :
    (max p (1 - p)) ^ (((3 : ℝ) - 1 / 10) * n) ≤ (27 / 200 : ℝ) ^ n := by
  have habs := abs_le.mp hp
  have hh0 : (0 : ℝ) ≤ max p (1 - p) :=
    (show 0 ≤ p by linarith).trans (le_max_left _ _)
  have hh1 : max p (1 - p) ≤ 501 / 1000 := max_le (by linarith) (by linarith)
  rw [Real.rpow_mul_natCast hh0]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hh0 _) (one_frame_three_base_le hh0 hh1) n

#print axioms oneFrame_finite
#print axioms exists_one_sided_compressible_bound
#print axioms one_frame_three_power_le

end FiniteMath.NearFair.Analytic
