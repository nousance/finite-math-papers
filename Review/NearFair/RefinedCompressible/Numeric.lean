module

public import Review.NearFair.RefinedCompressible.KernelNet

@[expose] public section

/-! # Rational certificates for the refined net estimates -/

namespace NearFair.RefinedCompressible

noncomputable section

theorem geometry_hundred {K : ℝ} (hK : 64 ≤ K) :
    2 * K + 1 ≤ 22 * K * Real.sqrt (1 / 100 : ℝ) := by
  have hs : (1 : ℝ) / 10 ≤ Real.sqrt (1 / 100 : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 22 * K by linarith)
  nlinarith

theorem geometry_thousand {K : ℝ} (hK : 64 ≤ K) :
    2 * K + 1 ≤ 65 * K * Real.sqrt (1 / 1000 : ℝ) := by
  have hs : (1 : ℝ) / 32 ≤ Real.sqrt (1 / 1000 : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 65 * K by linarith)
  nlinarith

theorem tensorBase_pow_hundred {ρ : ℝ} (hρ : 0 ≤ ρ) :
    tensorBase (1 / 100) ρ ^ 100 = 100 * Real.exp 1 * ρ ^ 99 := by
  have hA : ((Real.exp 1 / (1 / 100 : ℝ)) ^ (1 / 100 : ℝ)) ^ (100 : ℕ) =
      Real.exp 1 / (1 / 100 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hB : (ρ ^ (1 - 1 / 100 : ℝ)) ^ (100 : ℕ) = ρ ^ (99 : ℕ) := by
    rw [← Real.rpow_mul_natCast hρ]
    norm_num
  rw [tensorBase, mul_pow, hA, hB]
  ring

theorem tensorBase_pow_thousand {ρ : ℝ} (hρ : 0 ≤ ρ) :
    tensorBase (1 / 1000) ρ ^ 1000 = 1000 * Real.exp 1 * ρ ^ 999 := by
  have hA : ((Real.exp 1 / (1 / 1000 : ℝ)) ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) =
      Real.exp 1 / (1 / 1000 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hB : (ρ ^ (1 - 1 / 1000 : ℝ)) ^ (1000 : ℕ) = ρ ^ (999 : ℕ) := by
    rw [← Real.rpow_mul_natCast hρ]
    norm_num
  rw [tensorBase, mul_pow, hA, hB]
  ring

theorem tensorBase_second_le : tensorBase (1 / 100) ((733 : ℝ) / 2500) ≤ 63 / 200 := by
  apply le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) (by norm_num)
  rw [tensorBase_pow_hundred (by norm_num)]
  calc
    100 * Real.exp 1 * ((733 : ℝ) / 2500) ^ 99 ≤
        100 * 3 * ((733 : ℝ) / 2500) ^ 99 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (by norm_num)) (by positivity)
    _ ≤ ((63 : ℝ) / 200) ^ 100 := by norm_num

theorem tensorBase_third_le : tensorBase (1 / 100) ((1253 : ℝ) / 5000) ≤ 27 / 100 := by
  apply le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) (by norm_num)
  rw [tensorBase_pow_hundred (by norm_num)]
  calc
    100 * Real.exp 1 * ((1253 : ℝ) / 5000) ^ 99 ≤
        100 * 3 * ((1253 : ℝ) / 5000) ^ 99 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (by norm_num)) (by positivity)
    _ ≤ ((27 : ℝ) / 100) ^ 100 := by norm_num

theorem tensorBase_refined_coarse_le :
    tensorBase (1 / 1000) ((501 : ℝ) / 1000) ≤ 253 / 500 := by
  apply le_of_pow_le_pow_left₀ (by decide : (1000 : ℕ) ≠ 0) (by norm_num)
  rw [tensorBase_pow_thousand (by norm_num)]
  calc
    1000 * Real.exp 1 * ((501 : ℝ) / 1000) ^ 999 ≤
        1000 * 3 * ((501 : ℝ) / 1000) ^ 999 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (by norm_num)) (by positivity)
    _ ≤ ((253 : ℝ) / 500) ^ 1000 := by
      change 1000 * 3 * ((501 : ℝ) / 1000) ^ (99 + 100 * 9 : ℕ) ≤
        ((253 : ℝ) / 500) ^ (100 * 10 : ℕ)
      rw [pow_add, pow_mul, pow_mul]
      norm_num

end

end NearFair.RefinedCompressible
