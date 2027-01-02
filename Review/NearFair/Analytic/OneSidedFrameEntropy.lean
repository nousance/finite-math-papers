module

public import Review.NearFair.Analytic.OneSidedFrameFinite
public import Review.NearFair.BothCompressibleParams

@[expose] public section

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair

noncomputable section

theorem one_frame_entropy_budget (d : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    frameNetRoot d G * (G + 3) + ((d : ℝ) + 3) * frameThetaRoot d ≤ 1 / 50 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr := frameNetRoot_pos d hG
  have he : frameNetRoot d G * (G + d + 3) = 1 / 100 := by
    unfold frameNetRoot
    have hden : G + d + 3 ≠ 0 := by positivity
    field_simp
  have ht : ((d : ℝ) + 3) * frameThetaRoot d = 1 / 100 := by
    unfold frameThetaRoot
    have hden : (d : ℝ) + 3 ≠ 0 := by positivity
    field_simp
  nlinarith

theorem one_frame_entropy_le {h τ r G : ℝ} (hh : (1 : ℝ) / 2 ≤ h)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hG : 0 ≤ G)
    (d m n k J : ℕ) (hmn : m ≤ n) (hdef : n - m ≤ J)
    (hkr : (k : ℝ) ≤ r ^ 2 * n)
    (hbudget : r * (G + 3) + ((d : ℝ) + 3) * τ ≤ 1 / 50) :
    (n.choose k : ℝ) * G ^ k * (4 * (n : ℝ) + 3) ^ d *
      frameTensorBase (τ ^ 2) (h ^ d) ^ m ≤
        (4 * (n : ℝ) + 3) ^ d * Real.exp ((d : ℝ) * J) *
          h ^ (d * n) * Real.exp ((n : ℝ) / 50) := by
  have hh0 : 0 < h := by linarith
  have hnet := frame_net_cost_le hG hr hr1 n k hkr
  have ht := pow_le_pow_left₀
    (frameTensorBase_nonneg (sq_pos_of_pos hτ) (pow_nonneg hh0.le d))
    (frame_tensor_base_le hh hτ hτ1 d) m
  have hpow : d * m + d * (n - m) = d * n := by rw [← Nat.mul_add, Nat.add_sub_of_le hmn]
  have he : h ^ (d * m) = h ^ (d * n) * (h ^ (d * (n - m)))⁻¹ := by
    rw [← hpow, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hh0.ne'), mul_one]
  have hi : (h ^ (d * (n - m)))⁻¹ ≤ Real.exp ((d : ℝ) * J) := by
    apply (inverse_power_le_exp hh _).trans
    apply Real.exp_le_exp.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdef) (Nat.cast_nonneg d)
  have hbase : (h ^ d * Real.exp (((d : ℝ) + 3) * τ)) ^ m =
      h ^ (d * m) * Real.exp ((m : ℝ) * (((d : ℝ) + 3) * τ)) := by
    rw [mul_pow, ← pow_mul, ← Real.exp_natCast_mul]
  rw [hbase, he] at ht
  have ht' := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (pow_nonneg hh0.le _)) (Real.exp_pos _).le)
  have hprod := mul_le_mul
    (mul_le_mul_of_nonneg_right hnet (by positivity : (0 : ℝ) ≤ (4 * n + 3) ^ d))
    ht' (pow_nonneg (frameTensorBase_nonneg (sq_pos_of_pos hτ) (pow_nonneg hh0.le d)) m)
    (by positivity)
  refine hprod.trans ?_
  have halg : Real.exp ((n : ℝ) * (r * (G + 3))) * (4 * n + 3) ^ d *
      (h ^ (d * n) * Real.exp ((d : ℝ) * J) *
        Real.exp ((m : ℝ) * (((d : ℝ) + 3) * τ))) =
      (4 * (n : ℝ) + 3) ^ d * Real.exp ((d : ℝ) * J) * h ^ (d * n) *
        Real.exp ((n : ℝ) * (r * (G + 3)) + (m : ℝ) * (((d : ℝ) + 3) * τ)) := by
    rw [Real.exp_add]
    ring
  rw [halg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn)
    (show 0 ≤ ((d : ℝ) + 3) * τ by positivity)
  have hb := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg n)
  nlinarith only [hm, hb]

theorem one_frame_tenth_le {h : ℝ} (hh0 : 0 ≤ h) (hh : h ≤ 101 / 200) :
    h ^ (1 / 10 : ℝ) ≤ (19 : ℝ) / 20 := by
  apply le_of_pow_le_pow_left₀ (by decide : (10 : ℕ) ≠ 0) (by norm_num)
  have he : (h ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = h := by
    rw [← Real.rpow_mul_natCast hh0]
    norm_num
  rw [he]
  exact hh.trans (by norm_num)

theorem exp_fiftieth_le : Real.exp ((1 : ℝ) / 50) ≤ (26 : ℝ) / 25 := by
  have h := Tikhomirov.Compressible.exp_quarter_le
    (by norm_num : (0 : ℝ) ≤ 2 / 25) (by norm_num : (2 : ℝ) / 25 ≤ 1)
  norm_num at h ⊢
  exact h

theorem one_frame_main_relative_le {h : ℝ} (hh : (1 : ℝ) / 2 ≤ h)
    (hh1 : h ≤ 101 / 200) (d J n : ℕ) (hn : 1 ≤ n) :
    (4 * (n : ℝ) + 3) ^ d * Real.exp ((d : ℝ) * J) * h ^ (d * n) *
      Real.exp ((n : ℝ) / 50) ≤
        ((7 : ℝ) ^ d * Real.exp ((d : ℝ) * J)) * (n : ℝ) ^ d *
          ((247 : ℝ) / 250) ^ n * h ^ (((d : ℝ) - 1 / 10) * n) := by
  have hh0 : 0 < h := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpoly : (4 * (n : ℝ) + 3) ^ d ≤ (7 * (n : ℝ)) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hexp : Real.exp ((n : ℝ) / 50) ≤ ((26 : ℝ) / 25) ^ n := by
    calc Real.exp ((n : ℝ) / 50) = Real.exp ((1 : ℝ) / 50) ^ n := by
           rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_fiftieth_le n
  have hpow : h ^ (d * n) = h ^ (((d : ℝ) - 1 / 10) * n) *
      (h ^ (1 / 10 : ℝ)) ^ n := by
    rw [← Real.rpow_mul_natCast hh0.le, ← Real.rpow_add hh0]
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hb : h ^ (1 / 10 : ℝ) * (26 / 25 : ℝ) ≤ 247 / 250 := by
    have h := one_frame_tenth_le hh0.le hh1
    linarith
  calc
    _ ≤ (7 * (n : ℝ)) ^ d * Real.exp ((d : ℝ) * J) * h ^ (d * n) *
        ((26 : ℝ) / 25) ^ n :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le) (pow_nonneg hh0.le _))
        hexp (Real.exp_pos _).le (by positivity)
    _ = ((7 : ℝ) ^ d * Real.exp ((d : ℝ) * J)) * (n : ℝ) ^ d *
        (h ^ (1 / 10 : ℝ) * (26 / 25 : ℝ)) ^ n *
          h ^ (((d : ℝ) - 1 / 10) * n) := by
      rw [mul_pow, hpow, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb n) (by positivity))
      (Real.rpow_nonneg hh0.le _)

end

end FiniteMath.NearFair.Analytic
