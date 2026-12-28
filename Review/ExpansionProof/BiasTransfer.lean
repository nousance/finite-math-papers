module

public import Review.ExpansionProof.BiasLog

@[expose] public section

/-! # Bounds for orientations and for adjacent exponents -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset Core
open scoped Classical

variable {m S n k : ℕ} {V : Space m} {ρ δ : ℝ}

private theorem abs_signs (y : Fin m → Bool) (i : Fin m) : |signs y i| = 1 := by
  unfold signs
  cases h : y i <;> norm_num [h, sign, FiniteMath.Review.ExpansionGeometry.sign]

/-- A bound for all signed orientations, independent of the fair mass. -/
theorem sigma_bound (hs : (active V).card ≤ S) : |sigma V| ≤ 4 * (S : ℝ)^2 := by
  have hb (i j : Fin m) :
      |(∑ y ∈ accepted V, signs y i * signs y j) / (accepted V).card| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (accepted V).card)]
    refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
    simp only [abs_mul, abs_signs, sum_const, nsmul_eq_mul, mul_one]
    exact div_self_le_one _
  have hS : ((active V).card : ℝ) ≤ S := by exact_mod_cast hs
  rw [sigma_eq_sum, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (S : ℝ) ?_).trans ?_
  · intro i _
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1
      (fun j _ => hb i j)).trans (by
        rw [nsmul_eq_mul, mul_one]
        exact (Nat.cast_le.mpr (card_filter_le _ _)).trans hS))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _)

namespace Bias

theorem actual_le_one (V : Space m) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hd : |δ| ≤ 1 / 2) :
    actual ρ (pos ρ δ) (neg ρ δ) V ≤ 1 := by
  rw [← colMass_sum (pos_neg_sum ρ δ) m]
  apply sum_le_sum
  intro x _
  split
  · exact le_rfl
  · exact colMass_nonneg hr (pos_nonneg hr' hd) (neg_nonneg hr' hd) x

theorem actual_power_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    a^n = b^n * Real.exp ((n : ℝ) * Real.log (a / b)) := by
  rw [← Real.log_pow, Real.exp_log (pow_pos (div_pos ha hb) n), div_pow]
  field_simp

theorem actual_power_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) (e : ℝ) :
    a^n / (b^n * Real.exp e) = Real.exp ((n : ℝ) * Real.log (a / b) - e) := by
  rw [actual_power_eq ha hb, Real.exp_sub]
  field_simp

theorem actual_power_bounds {a b e c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |(n : ℝ) * Real.log (a / b) - e| ≤ c) :
    b^n * Real.exp (e - c) ≤ a^n ∧ a^n ≤ b^n * Real.exp (e + c) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rw [actual_power_eq ha hb]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb.le n) <;>
    exact Real.exp_le_exp.mpr (by linarith)

theorem power_shift {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hs : 1 ≤ 2 * 2^S * a) (hk : n - 1 ≤ k) (hk' : k ≤ n) :
    1 ≤ a^k / a^n ∧ a^k / a^n ≤ 2 * 2^S := by
  rw [le_div_iff₀ (pow_pos ha _), one_mul, div_le_iff₀ (pow_pos ha _)]
  refine ⟨pow_le_pow_of_le_one ha.le ha' hk', ?_⟩
  calc
    _ ≤ (2 * 2^S * a) * a^k := le_mul_of_one_le_left (pow_pos ha _).le hs
    _ = 2 * 2^S * a^(k + 1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le ha' (by omega))
      (by positivity)

end Bias

/-- The opposite-side exponent at gap one costs a bounded factor. -/
theorem bias_shift_estimate (hs : (active V).card ≤ S) (hf : 0 < fair V)
    (hr : 0 ≤ ρ) (h : ρ + δ^2 ≤ Bias.radius S) (hd : |δ| ≤ 1 / 2)
    (hk : n - 1 ≤ k) (hk' : k ≤ n) :
    let A := actual ρ (pos ρ δ) (neg ρ δ) V
    1 ≤ A^k / A^n ∧ A^k / A^n ≤ 2 * 2^S := by
  apply Bias.power_shift (Bias.actual_pos hs hf hr h)
    (Bias.actual_le_one V hr (Bias.inside hr h).1 hd) _ hk hk'
  exact (one_le_pow_mul_fair hs hf).trans (by
    have ho := Bias.actual_lower hs hf hr h
    nlinarith [mul_nonneg (by positivity : 0 ≤ (2 : ℝ)^S) (sub_nonneg.mpr ho)])

end FiniteMath.Boundary.Expansion
end
