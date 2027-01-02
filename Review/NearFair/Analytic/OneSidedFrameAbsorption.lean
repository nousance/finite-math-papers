module

public import Review.NearFair.Analytic.OneSidedFrameEntropy

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair

noncomputable section

theorem exists_one_frame_norm_constant (d : ℕ) :
    ∃ K : ℝ, 2 ≤ K ∧ 729 * Real.exp (-K ^ 2 / 64) ≤ ((1 : ℝ) / 2) ^ (4 * d) := by
  obtain ⟨K, hK, he⟩ := exists_frame_norm_constant (2 * d + 2)
  refine ⟨K, hK, ?_⟩
  have hn : 2 * (2 * d + 2) = 4 * d + 4 := by omega
  rw [hn, pow_add] at he
  norm_num at he
  have hpos : 0 ≤ ((1 : ℝ) / 2) ^ (4 * d) := by positivity
  nlinarith only [he, hpos]

theorem one_frame_norm_relative_le {h : ℝ} (hh : (1 : ℝ) / 2 ≤ h)
    (hh1 : h ≤ 101 / 200) (d n : ℕ) (hd : 1 ≤ d) :
    ((1 : ℝ) / 2) ^ (2 * d * n) ≤
      ((99 : ℝ) / 100) ^ n * h ^ (((d : ℝ) - 1 / 10) * n) := by
  have hh0 : 0 < h := by linarith
  have hh_le_one : h ≤ 1 := by linarith
  have hnd : n ≤ d * n := by nlinarith
  have he : ((1 : ℝ) / 2) ^ (2 * d * n) =
      ((1 : ℝ) / 2) ^ (d * n) * ((1 : ℝ) / 2) ^ (d * n) := by
    rw [← pow_add]
    congr 1
    ring
  have hpow : h ^ (d * n) ≤ h ^ (((d : ℝ) - 1 / 10) * n) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hh0 hh_le_one
    push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith only [hn0]
  rw [he]
  apply mul_le_mul
  · exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hnd).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 : ℝ) / 2 ≤ 99 / 100) n)
  · exact (pow_le_pow_left₀ (by norm_num) hh _).trans hpow
  · positivity
  · positivity

theorem one_frame_uniform_decay (d J : ℕ) (hd : 1 ≤ d) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ h : ℝ,
      1 / 2 ≤ h → h ≤ 101 / 200 →
      ((1 : ℝ) / 2) ^ (2 * d * n) +
        (4 * (n : ℝ) + 3) ^ d * Real.exp ((d : ℝ) * J) *
          h ^ (d * n) * Real.exp ((n : ℝ) / 50) ≤
            h ^ (((d : ℝ) - 1 / 10) * n) := by
  obtain ⟨N₁, hN₁⟩ := exists_polynomial_geometric_bound
    (a := (247 : ℝ) / 250) (b := (99 : ℝ) / 100)
    (B := (7 : ℝ) ^ d * Real.exp ((d : ℝ) * J))
    (by norm_num) (by norm_num) (by positivity) d
  obtain ⟨N₂, hN₂⟩ := exists_polynomial_geometric_bound
    (a := (99 : ℝ) / 100) (b := (199 : ℝ) / 200) (B := (2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 0
  refine ⟨N₁ + N₂ + 1, by omega, ?_⟩
  intro n hn h hh hh1
  have hh0 : 0 < h := by linarith
  have hmain := (one_frame_main_relative_le hh hh1 d J n (by omega)).trans
    (mul_le_mul_of_nonneg_right (hN₁ n (by omega)) (Real.rpow_nonneg hh0.le _))
  have hspec := one_frame_norm_relative_le hh hh1 d n hd
  have hp := hN₂ n (by omega)
  simp only [pow_zero, mul_one] at hp
  calc
    _ ≤ ((99 : ℝ) / 100) ^ n * h ^ (((d : ℝ) - 1 / 10) * n) +
        ((99 : ℝ) / 100) ^ n * h ^ (((d : ℝ) - 1 / 10) * n) := add_le_add hspec hmain
    _ = (2 * ((99 : ℝ) / 100) ^ n) * h ^ (((d : ℝ) - 1 / 10) * n) := by ring
    _ ≤ ((199 : ℝ) / 200) ^ n * h ^ (((d : ℝ) - 1 / 10) * n) :=
      mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hh0.le _)
    _ ≤ h ^ (((d : ℝ) - 1 / 10) * n) :=
      mul_le_of_le_one_left (Real.rpow_nonneg hh0.le _) (pow_le_one₀ (by norm_num) (by norm_num))

end

end FiniteMath.NearFair.Analytic
