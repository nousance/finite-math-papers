module

public import Review.RareZero.Multivariate.MaskEnergy

@[expose] public section

/-!
# Diffuse ternary sums from retained energy and fair-sign Rogozin

For coefficients bounded by `R`, the concentration times their Euclidean
norm is at most `64 R`, uniformly for zero density at most `1/4` and radius
at most `2 R`. A variance bound controls masks losing most of the energy;
on all other masks the checked fair-sign bound applies. The numerical
constant is deliberately inessential to the multivariate radius.
-/

namespace RareZero.Multivariate

open Finset Tikhomirov

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ternaryLevy_mul_norm_le {ρ R t : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 4) (x : ι → ℝ)
    (hR : 0 < R) (ht : t ≤ 2 * R) (hx : ∀ i, |x i| ≤ R) :
    ternaryLevy ρ x t * l2norm x ≤ 64 * R := by
  let N : ℝ := l2norm x
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hρlaw : ρ ≤ 1 := by linarith
  have hternary := isLaw_ternaryVec hρ0 hρlaw ι
  by_cases hNR : N ≤ R
  · have hle : ternaryLevy ρ x t ≤ 1 := hternary.levy_le_one _ _
    calc ternaryLevy ρ x t * N ≤ 1 * N := mul_le_mul_of_nonneg_right hle hN0
      _ ≤ 64 * R := by nlinarith
  · have hRN : R < N := lt_of_not_ge hNR
    have hN : 0 < N := hR.trans hRN
    have henergy : 0 < ∑ i, x i ^ 2 := by rw [← hN2]; positivity
    let Good : (ι → Bool) → Prop := fun θ => N ^ 2 / 4 ≤ maskEnergy x θ
    have hfair := isLaw_bernVec (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) ι
    have hgood (θ : ι → Bool) (hθ : Good θ) :
        levy (bernVec (1 / 2) ι) (fun b => ternarySum x (retainedVector θ b)) t ≤ 48 * R / N := by
      have hmasked0 : 0 ≤ l2norm (maskedCoefficients x θ) := Real.sqrt_nonneg _
      have hmasked : N / 2 ≤ l2norm (maskedCoefficients x θ) := by
        apply (sq_le_sq₀ (by positivity : 0 ≤ N / 2) hmasked0).mp
        have hs := l2norm_masked_sq x θ
        change N ^ 2 / 4 ≤ maskEnergy x θ at hθ
        nlinarith
      have hcoeff : ∀ i, |maskedCoefficients x θ i| ≤ R := by
        intro i
        cases h : θ i <;> simp [maskedCoefficients, h, hR.le, hx i]
      have hscalar := NearFair.TailSmallBall.signLevy_mul_norm_le
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        (maskedCoefficients x θ) hR ht hcoeff
      norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, min_self] at hscalar
      have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
        have h := Real.sqrt_le_sqrt (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
        rwa [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
      have hden : N / 4 ≤ Real.sqrt (1 / 2) * l2norm (maskedCoefficients x θ) := by
        have h := mul_le_mul hsqrt hmasked (by positivity : 0 ≤ N / 2) (Real.sqrt_nonneg _)
        nlinarith
      have hlev : 0 ≤ NearFair.TailSmallBall.signLevy (1 / 2) (maskedCoefficients x θ) t :=
        levy_nonneg hfair.nonneg _ _
      have hm := mul_le_mul_of_nonneg_left hden hlev
      have hbound : NearFair.TailSmallBall.signLevy (1 / 2) (maskedCoefficients x θ) t ≤
          48 * R / N := by
        apply (le_div_iff₀ hN).mpr
        nlinarith
      simp_rw [ternarySum_retained_eq_signSum]
      exact hbound
    have hbad : prob (bernVec (1 - ρ) ι) (fun θ => ¬Good θ) ≤ 4 * (R / N) ^ 2 := by
      have h := prob_maskEnergy_small_le hρ0 hρ1 hR.le x hx henergy
      rw [← hN2] at h
      change prob (bernVec (1 - ρ) ι) (fun θ => ¬N ^ 2 / 4 ≤ maskEnergy x θ) ≤ _
      simp only [not_le]
      refine h.trans_eq ?_
      rw [div_pow]
      ring
    have hmask := isLaw_bernVec (by linarith : 0 ≤ 1 - ρ) (by linarith : 1 - ρ ≤ 1) ι
    have hbad0 := hmask.prob_nonneg (fun θ => ¬Good θ)
    have hmix := ternaryLevy_le_good_sign_mask hρ0 hρlaw x t Good hgood
    have hu0 : 0 ≤ 48 * R / N := by positivity
    have hsum : ternaryLevy ρ x t ≤ 48 * (R / N) + 4 * (R / N) ^ 2 := by
      have hproduct := mul_nonneg hu0 hbad0
      rw [show 48 * R / N = 48 * (R / N) by ring] at hmix hproduct
      nlinarith only [hmix, hbad, hproduct]
    have hratio0 : 0 ≤ R / N := div_nonneg hR.le hN.le
    have hratio1 : R / N ≤ 1 := (div_le_one hN).mpr hRN.le
    have hlin : ternaryLevy ρ x t ≤ 64 * (R / N) := by
      nlinarith [mul_nonneg hratio0 (sub_nonneg.mpr hratio1)]
    calc ternaryLevy ρ x t * N ≤ (64 * (R / N)) * N :=
          mul_le_mul_of_nonneg_right hlin hN.le
      _ = 64 * R := by rw [mul_assoc, div_mul_cancel₀ _ hN.ne']

end

end RareZero.Multivariate
