module

public import Review.NearFair.Rectangular
public import Review.Tikhomirov.TheoremA.Params

@[expose] public section

/-! # Exponential bookkeeping for finitely many missing rows -/

namespace NearFair.Rectangular

open Tikhomirov Tikhomirov.TheoremA

noncomputable section

/-- Losing at most `j` rows costs a fixed exponential factor, which can be
absorbed by the freely chosen saving in the lattice-count theorem. -/
theorem lattice_tensor_product_le {K C T : ℝ} {n m N j : ℕ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hmn : m ≤ n) (hdef : n - m ≤ j)
    (hNT : (N : ℝ) * T ≤ 1) (hN : (N : ℝ) ≤ (2 : ℝ) ^ n) :
    (K * N) ^ n * (C * T) ^ m ≤ (K * max 1 C * (2 : ℝ) ^ j) ^ n := by
  have hnt0 : 0 ≤ (N : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) hT
  have hprod : (N : ℝ) ^ n * T ^ m ≤ ((2 : ℝ) ^ j) ^ n := by
    calc (N : ℝ) ^ n * T ^ m
        = (N : ℝ) ^ (n - m) * ((N : ℝ) * T) ^ m := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]
      _ ≤ (N : ℝ) ^ (n - m) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hnt0 hNT) (by positivity)
      _ = (N : ℝ) ^ (n - m) := mul_one _
      _ ≤ ((2 : ℝ) ^ n) ^ (n - m) := pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
      _ ≤ ((2 : ℝ) ^ n) ^ j :=
        pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hdef
      _ = ((2 : ℝ) ^ j) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hCpow : C ^ m ≤ (max 1 C) ^ n :=
    (pow_le_pow_left₀ hC (le_max_right _ _) m).trans
      (pow_le_pow_right₀ (le_max_left _ _) hmn)
  calc (K * N) ^ n * (C * T) ^ m
      = K ^ n * C ^ m * ((N : ℝ) ^ n * T ^ m) := by rw [mul_pow, mul_pow]; ring
    _ ≤ (K ^ n * (max 1 C) ^ n) * (((2 : ℝ) ^ j) ^ n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hCpow (pow_nonneg hK _)) hprod
        (by positivity) (by positivity)
    _ = (K * max 1 C * (2 : ℝ) ^ j) ^ n := by rw [mul_pow, mul_pow]

theorem lattice_term_le {K C T M : ℝ} {n m N j : ℕ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hmn : m ≤ n) (hdef : n - m ≤ j)
    (hNT : (N : ℝ) * T ≤ 1) (hN : (N : ℝ) ≤ (2 : ℝ) ^ n) :
    (16 : ℝ) ^ n * (Real.exp (-(M * n)) * (K * N) ^ n) * (C * T) ^ m ≤
      (16 * K * max 1 C * (2 : ℝ) ^ j * Real.exp (-M)) ^ n := by
  calc (16 : ℝ) ^ n * (Real.exp (-(M * n)) * (K * N) ^ n) * (C * T) ^ m
      = (16 : ℝ) ^ n * Real.exp (-(M * n)) * ((K * N) ^ n * (C * T) ^ m) := by ring
    _ ≤ (16 : ℝ) ^ n * Real.exp (-(M * n)) * (K * max 1 C * (2 : ℝ) ^ j) ^ n :=
      mul_le_mul_of_nonneg_left (lattice_tensor_product_le hK hC hT hmn hdef hNT hN)
        (by positivity)
    _ = (16 * K * max 1 C * (2 : ℝ) ^ j * Real.exp (-M)) ^ n := by
      rw [show -(M * (n : ℝ)) = (n : ℝ) * (-M) by ring, Real.exp_natCast_mul]
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring

theorem spectral_term_le {K : ℝ} {n m : ℕ} (hmn : m ≤ n) :
    (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(K ^ 2 * n / 16)) ≤
      (81 * Real.exp (-(K ^ 2 / 16))) ^ n := by
  have h9 : (9 : ℝ) ^ m ≤ 9 ^ n := pow_le_pow_right₀ (by norm_num) hmn
  calc (9 : ℝ) ^ n * 9 ^ m * Real.exp (-(K ^ 2 * n / 16))
      ≤ (9 : ℝ) ^ n * 9 ^ n * Real.exp (-(K ^ 2 * n / 16)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 (by positivity)) (by positivity)
    _ = (81 * Real.exp (-(K ^ 2 / 16))) ^ n := by
      rw [show -(K ^ 2 * (n : ℝ) / 16) = (n : ℝ) * (-(K ^ 2 / 16)) by ring,
        Real.exp_natCast_mul, ← mul_pow, ← mul_pow]
      norm_num

end

end NearFair.Rectangular
