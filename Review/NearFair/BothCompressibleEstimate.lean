module

public import Review.NearFair.BothCompressibleNumerics

@[expose] public section

/-! # Closing the exponential estimate for two frame nets -/

namespace NearFair

open Tikhomirov Finset

noncomputable section

theorem frame_tensor_power_le {h τ r : ℝ} (hh : (1 : ℝ) / 2 ≤ h)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (d n k : ℕ) (hk : k ≤ n)
    (hkr : (k : ℝ) ≤ r ^ 2 * n) :
    ((Real.exp 1 / τ ^ 2) ^ (τ ^ 2) * (h ^ d) ^ (1 - τ ^ 2)) ^ (2 * (n - k)) ≤
      h ^ (2 * d * n) * Real.exp ((n : ℝ) * (2 * ((d : ℝ) + 3) * τ + 2 * d * r ^ 2)) := by
  have hh0 : 0 < h := by linarith
  have hb := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
    (frame_tensor_base_le hh hτ hτ1 d) (2 * (n - k))
  have hexp : d * (2 * (n - k)) + 2 * d * k = 2 * d * n := by
    calc d * (2 * (n - k)) + 2 * d * k = 2 * d * ((n - k) + k) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hk]
  have he : h ^ (d * (2 * (n - k))) = h ^ (2 * d * n) * (h ^ (2 * d * k))⁻¹ := by
    rw [← hexp, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh0.ne'), mul_one]
  have hi := inverse_power_le_exp hh (2 * d * k)
  have hR : (h ^ d * Real.exp (((d : ℝ) + 3) * τ)) ^ (2 * (n - k)) =
      h ^ (d * (2 * (n - k))) * Real.exp ((2 * (n - k) : ℕ) * (((d : ℝ) + 3) * τ)) := by
    rw [mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
  rw [hR, he] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (pow_nonneg hh0.le _)) (Real.exp_pos _).le)
  refine hb'.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh0.le _)
  apply Real.exp_le_exp.mpr
  push_cast
  rw [Nat.cast_sub hk]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hdiff : 0 ≤ 2 * (k : ℝ) * ((d : ℝ) + 3) * τ := by positivity
  have hkmul := mul_le_mul_of_nonneg_left hkr (show (0 : ℝ) ≤ 2 * d by positivity)
  nlinarith

theorem two_frame_entropy_le {h τ r G : ℝ} (hh : (1 : ℝ) / 2 ≤ h)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hG : 0 ≤ G)
    (d n k : ℕ) (hk : k ≤ n) (hkr : (k : ℝ) ≤ r ^ 2 * n)
    (hbudget : 2 * r * (G + 3) + 2 * ((d : ℝ) + 3) * τ + 2 * d * r ^ 2 ≤ 1 / 8) :
    (n.choose k : ℝ) ^ 2 * G ^ (2 * k) * (4 * (n : ℝ) + 3) ^ (2 * d) *
      ((Real.exp 1 / τ ^ 2) ^ (τ ^ 2) * (h ^ d) ^ (1 - τ ^ 2)) ^ (2 * (n - k)) ≤
        (4 * (n : ℝ) + 3) ^ (2 * d) * h ^ (2 * d * n) * Real.exp ((n : ℝ) / 8) := by
  have hn := frame_net_cost_le hG hr hr1 n k hkr
  have hn2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hG k)) hn 2
  have hnet : (n.choose k : ℝ) ^ 2 * G ^ (2 * k) ≤
      Real.exp (2 * (n : ℝ) * (r * (G + 3))) := by
    calc (n.choose k : ℝ) ^ 2 * G ^ (2 * k) = ((n.choose k : ℝ) * G ^ k) ^ 2 := by
           rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
      _ ≤ _ := hn2
      _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  have ht := frame_tensor_power_le hh hτ hτ1 d n k hk hkr
  have h1 := mul_le_mul
    (mul_le_mul_of_nonneg_right hnet (by positivity : (0 : ℝ) ≤ (4 * n + 3) ^ (2 * d)))
    ht (by positivity) (by positivity)
  refine h1.trans ?_
  have he : Real.exp (2 * (n : ℝ) * (r * (G + 3))) * (4 * n + 3) ^ (2 * d) *
      (h ^ (2 * d * n) * Real.exp ((n : ℝ) * (2 * ((d : ℝ) + 3) * τ + 2 * d * r ^ 2))) =
      (4 * (n : ℝ) + 3) ^ (2 * d) * h ^ (2 * d * n) *
        Real.exp ((n : ℝ) * (2 * r * (G + 3) + 2 * ((d : ℝ) + 3) * τ + 2 * d * r ^ 2)) := by
    rw [show (n : ℝ) * (2 * r * (G + 3) + 2 * ((d : ℝ) + 3) * τ + 2 * d * r ^ 2) =
      2 * (n : ℝ) * (r * (G + 3)) + (n : ℝ) * (2 * ((d : ℝ) + 3) * τ + 2 * d * r ^ 2) by ring,
      Real.exp_add]
    ring
  rw [he]
  have hh0 : 0 < h := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg n)]

theorem exp_eighth_le : Real.exp ((1 : ℝ) / 8) ≤ (5 : ℝ) / 4 := by
  have h := Tikhomirov.Compressible.exp_quarter_le
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
  norm_num at h ⊢
  exact h

theorem two_frame_main_relative_le {h : ℝ} (hh : (1 : ℝ) / 2 ≤ h)
    (hh1 : h ≤ 3 / 4) (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (4 * (n : ℝ) + 3) ^ (2 * d) * h ^ (2 * d * n) * Real.exp ((n : ℝ) / 8) ≤
      (7 : ℝ) ^ (2 * d) * (n : ℝ) ^ (2 * d) * ((15 : ℝ) / 16) ^ n * h ^ ((2 * d - 1) * n) := by
  have hh0 : 0 < h := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpoly : (4 * (n : ℝ) + 3) ^ (2 * d) ≤ (7 * (n : ℝ)) ^ (2 * d) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hexp : Real.exp ((n : ℝ) / 8) ≤ ((5 : ℝ) / 4) ^ n := by
    calc Real.exp ((n : ℝ) / 8) = Real.exp ((1 : ℝ) / 8) ^ n := by
           rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_eighth_le n
  have hpow : h ^ (2 * d * n) = h ^ ((2 * d - 1) * n) * h ^ n := by
    rw [← pow_add]
    congr 1
    have he : 2 * d - 1 + 1 = 2 * d := by omega
    nlinarith
  have hb : h * (5 / 4 : ℝ) ≤ 15 / 16 := by linarith
  calc
    _ ≤ (7 * (n : ℝ)) ^ (2 * d) * h ^ (2 * d * n) * ((5 : ℝ) / 4) ^ n :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpoly (pow_nonneg hh0.le _)) hexp
        (Real.exp_pos _).le (by positivity)
    _ = (7 : ℝ) ^ (2 * d) * (n : ℝ) ^ (2 * d) * (h * (5 / 4 : ℝ)) ^ n * h ^ ((2 * d - 1) * n) := by
      rw [mul_pow, hpow, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb n) (by positivity))
      (pow_nonneg hh0.le _)

end

end NearFair
