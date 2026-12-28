module

public import Review.MarginPolyExtra.Reduction

@[expose] public section

/-! # A uniform one-dimensional Gaussian estimate for the circle integral -/

noncomputable section
namespace MarginPoly.Sharp
open Finset MarginCost MeasureTheory
open scoped Real Classical

variable {x w : ℝ}

lemma quartic (x : ℝ) :
    2 * π ^ 2 * x ^ 2 - (1 - Real.cos (2 * π * x)) ≤ 4096 * x ^ 4 := by
  let u := 2 * π * x
  have c : Real.cos u - (1 - u ^ 2 / 2) ≤ |u| ^ 4 := by
    by_cases h : |u| ≤ 1
    · exact (le_abs_self _).trans ((Real.cos_bound h).trans (mul_le_of_le_one_right
        (by positivity) (by norm_num)))
    have a : u ^ 2 ≤ |u| ^ 4 := by rw [← sq_abs]; exact pow_le_pow_right₀ (by linarith) (by decide)
    linarith [Real.cos_le_one u, sq_nonneg u]
  have b : |u| ^ 4 ≤ 4096 * x ^ 4 := by
    have a : |u| ≤ 8 * |x| := by
      rw [show u = _ from rfl, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)
    refine (pow_le_pow_left₀ (abs_nonneg _) a 4).trans (le_of_eq ?_)
    rw [mul_pow, show |x| ^ 4 = x ^ 4 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]]
    norm_num
  have := c.trans b
  unfold u at this
  linarith

lemma gaussian_error (hw : 0 < w) (hx : |x| ≤ 1 / 2) :
    Real.exp (-(w * (1 - Real.cos (2 * π * x)))) ≤
      Real.exp (-(2 * π ^ 2 * w) * x ^ 2) + 4096 / w * Real.exp (-(4 * w) * x ^ 2) := by
  let A := 2 * π ^ 2 * x ^ 2
  let D := 1 - Real.cos (2 * π * x)
  have d : 8 * x ^ 2 ≤ D := by
    have h := Real.cos_le_one_sub_mul_cos_sq (x := 2 * π * x) (by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]; nlinarith [Real.pi_pos])
    have e : 2 / π ^ 2 * (2 * π * x) ^ 2 = 8 * x ^ 2 := by field_simp; ring
    unfold D; linarith
  have split : Real.exp (-(w * D)) ≤
      Real.exp (-(w * A)) + w * (A - D) * Real.exp (-(w * D)) := by
    have c := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(w * (A - D))))
      (Real.exp_pos (-(w * D))).le
    rw [← Real.exp_add, show -(w * (A - D)) + -(w * D) = -(w * A) by ring] at c
    linarith
  have e : (w * x ^ 2) ^ 2 ≤ Real.exp (4 * w * x ^ 2) := by
    have a : w * x ^ 2 ≤ Real.exp (2 * w * x ^ 2) := by
      linarith [Real.add_one_le_exp (2 * w * x ^ 2), show 0 ≤ w * x ^ 2 by positivity]
    refine (pow_le_pow_left₀ (by positivity) a 2).trans (le_of_eq ?_)
    rw [sq, ← Real.exp_add]; congr 1; ring
  have b : w * (A - D) ≤ 4096 / w * Real.exp (4 * w * x ^ 2) := by
    calc _ ≤ w * (4096 * x ^ 4) := mul_le_mul_of_nonneg_left (quartic x) hw.le
      _ = 4096 / w * (w * x ^ 2) ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  refine split.trans (add_le_add (le_of_eq ?_) ?_)
  · unfold A; congr 1; ring
  refine (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
    linarith [mul_le_mul_of_nonneg_left d hw.le])) (by positivity)

lemma gaussian_half (hw : 0 < w) :
    (∫ x in (-(1 / 2 : ℝ))..(1 / 2), Real.exp (-w * x ^ 2)) ≤ √(π / w) := by
  rw [intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2), ← integral_gaussian]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hw)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)

/-- The relative error in the Gaussian upper bound is O(1/w). -/
theorem J_sharp (hw : 0 < w) :
    J w ≤ Real.exp (16384 / w) * (√(2 * π * w))⁻¹ := by
  have pi0 := Real.pi_pos
  have m : √(π / (2 * π ^ 2 * w)) = (√(2 * π * w))⁻¹ := by
    rw [← Real.sqrt_inv]; congr 1; field_simp
  have b : √(π / (4 * w)) ≤ 4 * (√(2 * π * w))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← Real.sqrt_mul (by positivity),
      Real.sqrt_le_iff]
    rw [show π / (4 * w) * (2 * π * w) = π ^ 2 / 2 by field_simp; norm_num]
    exact ⟨by norm_num, by nlinarith [Real.pi_le_four]⟩
  have g := gaussian_half (show 0 < 2 * π ^ 2 * w by positivity)
  rw [m] at g
  have a := (gaussian_half (show 0 < 4 * w by positivity)).trans b
  rw [J_eq]
  calc _ ≤ ∫ x in (-(1 / 2 : ℝ))..(1 / 2),
          (Real.exp (-(2 * π ^ 2 * w) * x ^ 2) +
            4096 / w * Real.exp (-(4 * w) * x ^ 2)) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · exact fun _ hx => gaussian_error hw (abs_le.2 hx)
    _ ≤ (√(2 * π * w))⁻¹ + 4096 / w * (4 * (√(2 * π * w))⁻¹) := by
          rw [intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul]
          exact add_le_add g (mul_le_mul_of_nonneg_left a (by positivity))
    _ = (16384 / w + 1) * (√(2 * π * w))⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)

end MarginPoly.Sharp
