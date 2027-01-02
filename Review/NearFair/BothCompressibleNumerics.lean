module

public import Review.NearFair.Compressible.Estimate
public import Review.NearFair.CopyRelative

@[expose] public section

/-! # Uniform entropy bookkeeping for two compressible kernel frames -/

namespace NearFair

open Tikhomirov Finset

noncomputable section

theorem frame_net_cost_le {G τ : ℝ} (hG : 0 ≤ G) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (n k : ℕ) (hk : (k : ℝ) ≤ τ ^ 2 * n) :
    (n.choose k : ℝ) * G ^ k ≤ Real.exp ((n : ℝ) * (τ * (G + 3))) := by
  have hδ : 0 < τ ^ 2 := by positivity
  have hinv : 1 / τ ≤ Real.exp (1 / τ) := Tikhomirov.Compressible.self_le_exp _
  have hinv2 : 1 / τ ^ 2 ≤ Real.exp (2 / τ) := by
    calc 1 / τ ^ 2 = (1 / τ) ^ 2 := by rw [one_div_pow]
      _ ≤ Real.exp (1 / τ) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
      _ = Real.exp (2 / τ) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have h1 : (n.choose k : ℝ) ≤
      Real.exp (2 / τ * (τ ^ 2 * n)) * Real.exp (τ ^ 2 * n) :=
    (Tikhomirov.Compressible.choose_le_inv_pow_mul_exp hδ).trans
      (mul_le_mul_of_nonneg_right
        (Tikhomirov.Compressible.pow_le_exp_mul (by positivity) hinv2 (by positivity) hk)
        (Real.exp_pos _).le)
  have h2 : G ^ k ≤ Real.exp (G * (τ ^ 2 * n)) :=
    Tikhomirov.Compressible.pow_le_exp_mul hG
      (Tikhomirov.Compressible.self_le_exp _) hG hk
  have h3 := mul_le_mul h1 h2 (pow_nonneg hG _) (by positivity)
  refine h3.trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht : τ ^ 2 ≤ τ := by nlinarith
  have htdiv : 2 / τ * τ ^ 2 = 2 * τ := by field_simp
  have he : 2 / τ * (τ ^ 2 * n) + τ ^ 2 * n + G * (τ ^ 2 * n) =
      n * (2 * τ + τ ^ 2 + G * τ ^ 2) := by
    rw [← mul_assoc (2 / τ), htdiv]
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  nlinarith [mul_le_mul_of_nonneg_left ht hG]

theorem half_ge_exp_neg_one : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg]
  simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) he

theorem inverse_power_le_exp {h : ℝ} (hh : (1 : ℝ) / 2 ≤ h) (d : ℕ) :
    (h ^ d)⁻¹ ≤ Real.exp d := by
  have hh0 : 0 < h := by linarith
  have hexp : Real.exp (-(d : ℝ)) ≤ h ^ d := by
    calc Real.exp (-(d : ℝ)) = Real.exp (-1) ^ d := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ h ^ d := pow_le_pow_left₀ (Real.exp_pos _).le (half_ge_exp_neg_one.trans hh) d
  calc (h ^ d)⁻¹ ≤ (Real.exp (-(d : ℝ)))⁻¹ := inv_anti₀ (Real.exp_pos _) hexp
    _ = Real.exp d := by rw [← Real.exp_neg, neg_neg]

/-- The tensorization base differs from `h^d` by at most this explicit
small exponential. Squaring the parameter avoids any limiting argument. -/
theorem frame_tensor_base_le {h τ : ℝ} (hh : (1 : ℝ) / 2 ≤ h)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (d : ℕ) :
    (Real.exp 1 / τ ^ 2) ^ (τ ^ 2) * (h ^ d) ^ (1 - τ ^ 2) ≤
      h ^ d * Real.exp (((d : ℝ) + 3) * τ) := by
  have hh0 : 0 < h := by linarith
  have hq : 0 < h ^ d := pow_pos hh0 d
  have hinv : 1 / τ ≤ Real.exp (1 / τ) := Tikhomirov.Compressible.self_le_exp _
  have hinv2 : 1 / τ ^ 2 ≤ Real.exp (2 / τ) := by
    calc 1 / τ ^ 2 = (1 / τ) ^ 2 := by rw [one_div_pow]
      _ ≤ Real.exp (1 / τ) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
      _ = Real.exp (2 / τ) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have ha : Real.exp 1 / τ ^ 2 ≤ Real.exp (1 + 2 / τ) := by
    rw [Real.exp_add, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv2 (Real.exp_pos _).le
  have hb : (Real.exp 1 / τ ^ 2) ^ (τ ^ 2) ≤ Real.exp ((1 + 2 / τ) * τ ^ 2) :=
    Tikhomirov.Compressible.rpow_le_exp_mul (by positivity) ha (by positivity) (by positivity) le_rfl
  have hc : (h ^ d) ^ (1 - τ ^ 2) ≤ h ^ d * Real.exp ((d : ℝ) * τ ^ 2) := by
    rw [Real.rpow_sub hq, Real.rpow_one, div_eq_mul_inv, ← Real.inv_rpow hq.le]
    apply mul_le_mul_of_nonneg_left _ hq.le
    exact Tikhomirov.Compressible.rpow_le_exp_mul (by positivity)
      (inverse_power_le_exp hh d) (Nat.cast_nonneg d) (by positivity) le_rfl
  have hbc := mul_le_mul hb hc (Real.rpow_nonneg hq.le _) (Real.exp_pos _).le
  refine hbc.trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hq.le
  apply Real.exp_le_exp.mpr
  have he : (1 + 2 / τ) * τ ^ 2 = τ ^ 2 + 2 * τ := by field_simp
  rw [he]
  have ht : τ ^ 2 ≤ τ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d)]

end

end NearFair
