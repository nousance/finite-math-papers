module

public import Review.NearFair.BothCompressibleParams

@[expose] public section

/-! # Uniform absorption of the two-frame polynomial and spectral tails -/

namespace NearFair

open Tikhomirov Finset

noncomputable section

theorem two_frame_uniform_decay (d : ℕ) (hd : 1 ≤ d) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ h : ℝ, 1 / 2 ≤ h → h ≤ 3 / 4 →
      2 * (((1 : ℝ) / 2) ^ (2 * d)) ^ n +
        (4 * (n : ℝ) + 3) ^ (2 * d) * h ^ (2 * d * n) * Real.exp ((n : ℝ) / 8) ≤
          h ^ ((2 * d - 1) * n) := by
  obtain ⟨N₁, hN₁⟩ := exists_polynomial_geometric_bound
    (a := (15 : ℝ) / 16) (b := (31 : ℝ) / 32) (B := (7 : ℝ) ^ (2 * d))
    (by norm_num) (by norm_num) (by positivity) (2 * d)
  obtain ⟨N₂, hN₂⟩ := exists_polynomial_geometric_bound
    (a := (31 : ℝ) / 32) (b := (63 : ℝ) / 64) (B := (3 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 0
  refine ⟨N₁ + N₂ + 1, by omega, ?_⟩
  intro n hn h hh hh1
  have hh0 : 0 < h := by linarith
  have hn1 : 1 ≤ n := by omega
  have hp := hN₁ n (by omega)
  have hp2 := hN₂ n (by omega)
  simp only [pow_zero, mul_one] at hp2
  have hmain := (two_frame_main_relative_le hh hh1 d n hd hn1).trans
    (mul_le_mul_of_nonneg_right hp (pow_nonneg hh0.le _))
  have he : (((1 : ℝ) / 2) ^ (2 * d)) ^ n =
      ((1 : ℝ) / 2) ^ n * ((1 : ℝ) / 2) ^ ((2 * d - 1) * n) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have hd1 : 2 * d - 1 + 1 = 2 * d := by omega
    nlinarith
  have hnorm : 2 * (((1 : ℝ) / 2) ^ (2 * d)) ^ n ≤
      2 * ((31 : ℝ) / 32) ^ n * h ^ ((2 * d - 1) * n) := by
    rw [he, ← mul_assoc]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
        (by norm_num : (1 : ℝ) / 2 ≤ 31 / 32) n) (by norm_num))
      (pow_le_pow_left₀ (by norm_num) hh _) (by positivity) (by positivity)
  calc
    _ ≤ 2 * ((31 : ℝ) / 32) ^ n * h ^ ((2 * d - 1) * n) +
        ((31 : ℝ) / 32) ^ n * h ^ ((2 * d - 1) * n) := add_le_add hnorm hmain
    _ = 3 * ((31 : ℝ) / 32) ^ n * h ^ ((2 * d - 1) * n) := by ring
    _ ≤ ((63 : ℝ) / 64) ^ n * h ^ ((2 * d - 1) * n) :=
      mul_le_mul_of_nonneg_right hp2 (pow_nonneg hh0.le _)
    _ ≤ h ^ ((2 * d - 1) * n) := by
      exact mul_le_of_le_one_left (pow_nonneg hh0.le _) (pow_le_one₀ (by norm_num) (by norm_num))

end

end NearFair
