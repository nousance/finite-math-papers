module

public import Review.RareZero.Mask.SmallBall
public import Review.Tikhomirov.Rounding.Moments

@[expose] public section

/-!
# Energy retained by an independent zero mask

The exact variance of the retained squared norm gives a uniform estimate
for masks that lose most of the energy. This supplies the diffuse branch
of ternary multivariate anticoncentration using the checked fair-sign
Rogozin inequality, without a new normal-approximation input.
-/

namespace RareZero.Multivariate

open Finset Tikhomirov

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def maskedCoefficients (x : ι → ℝ) (θ : ι → Bool) : ι → ℝ :=
  fun i => if θ i then x i else 0

def maskEnergy (x : ι → ℝ) (θ : ι → Bool) : ℝ :=
  ∑ i, bit (θ i) * x i ^ 2

omit [DecidableEq ι] in
theorem maskEnergy_nonneg (x : ι → ℝ) (θ : ι → Bool) : 0 ≤ maskEnergy x θ := by
  apply sum_nonneg
  intro i _
  cases θ i <;> simp [bit, sq_nonneg]

omit [DecidableEq ι] in
theorem l2norm_masked_sq (x : ι → ℝ) (θ : ι → Bool) :
    l2norm (maskedCoefficients x θ) ^ 2 = maskEnergy x θ := by
  rw [l2norm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  apply sum_congr rfl
  intro i _
  cases h : θ i <;> simp [maskedCoefficients, bit, h]

omit [DecidableEq ι] in
/-- The centered energy is a sum of independent centered coordinate terms. -/
theorem maskEnergy_sub_mean (q : ℝ) (x : ι → ℝ) (θ : ι → Bool) :
    maskEnergy x θ - q * ∑ i, x i ^ 2 = ∑ i, (bit (θ i) - q) * x i ^ 2 := by
  rw [maskEnergy, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Exact variance, valid as an algebraic identity for every real `q`. -/
theorem maskEnergy_variance (q : ℝ) (x : ι → ℝ) :
    (∑ θ, bernVec q ι θ * (maskEnergy x θ - q * ∑ i, x i ^ 2) ^ 2) =
      q * (1 - q) * ∑ i, x i ^ 4 := by
  simp_rw [maskEnergy_sub_mean]
  rw [bernVec, Tikhomirov.Rounding.sum_piW_sq_sum (fun _ => sum_bern q)
    (fun i b => (bit b - q) * x i ^ 2) (fun i => by simp [bern, bit]; ring)]
  calc (∑ i, ∑ b, bern q b * ((bit b - q) * x i ^ 2) ^ 2) =
      (∑ i, q * (1 - q) * x i ^ 4) := by
        apply sum_congr rfl
        intro i _
        simp [bern, bit]
        ring
    _ = q * (1 - q) * ∑ i, x i ^ 4 := (mul_sum _ _ _).symm

theorem maskEnergy_variance_le {q R : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : 0 ≤ R) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ R) :
    (∑ θ, bernVec q ι θ * (maskEnergy x θ - q * ∑ i, x i ^ 2) ^ 2) ≤
      R ^ 2 * ∑ i, x i ^ 2 := by
  rw [maskEnergy_variance]
  have hq : q * (1 - q) ≤ 1 := by
    calc q * (1 - q) ≤ q * 1 := mul_le_mul_of_nonneg_left (by linarith) hq0
      _ ≤ 1 := by simpa using hq1
  calc
    q * (1 - q) * (∑ i, x i ^ 4) ≤ (∑ i, x i ^ 4) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq
        (sum_nonneg fun i _ => by positivity : 0 ≤ ∑ i, x i ^ 4)
    _ ≤ R ^ 2 * ∑ i, x i ^ 2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have hs : x i ^ 2 ≤ R ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x i)) hR).mpr (hx i)
      nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (x i))]

/-- A retained mask loses three quarters of the squared norm with
probability at most `4 R² / ‖x‖₂²`, uniformly for `ρ ≤ 1/4`. -/
theorem prob_maskEnergy_small_le {ρ R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 4)
    (hR : 0 ≤ R) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ R)
    (henergy : 0 < ∑ i, x i ^ 2) :
    prob (bernVec (1 - ρ) ι) (fun θ => maskEnergy x θ < (∑ i, x i ^ 2) / 4) ≤
      4 * R ^ 2 / ∑ i, x i ^ 2 := by
  let W : ℝ := ∑ i, x i ^ 2
  have hW : 0 < W := henergy
  have hq0 : 0 ≤ 1 - ρ := by linarith
  have hq1 : 1 - ρ ≤ 1 := by linarith
  have hμ := isLaw_bernVec hq0 hq1 ι
  have hcontain (θ : ι → Bool) (hθ : maskEnergy x θ < W / 4) :
      W / 2 ≤ |maskEnergy x θ - (1 - ρ) * W| := by
    have hmul := mul_le_mul_of_nonneg_right hρ1 hW.le
    have habs := neg_le_abs (maskEnergy x θ - (1 - ρ) * W)
    nlinarith
  have hCheb := Tikhomirov.Rounding.prob_abs_ge_le hμ.nonneg
    (fun θ => maskEnergy x θ - (1 - ρ) * W) (by positivity : 0 < W / 2)
  have hvar := maskEnergy_variance_le hq0 hq1 hR x hx
  calc prob (bernVec (1 - ρ) ι) (fun θ => maskEnergy x θ < W / 4)
      ≤ prob (bernVec (1 - ρ) ι)
          (fun θ => W / 2 ≤ |maskEnergy x θ - (1 - ρ) * W|) := prob_mono hμ.nonneg hcontain
    _ ≤ (∑ θ, bernVec (1 - ρ) ι θ * (maskEnergy x θ - (1 - ρ) * W) ^ 2) / (W / 2) ^ 2 := hCheb
    _ ≤ (R ^ 2 * W) / (W / 2) ^ 2 :=
      div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = 4 * R ^ 2 / W := by field_simp [hW.ne']; ring

end

end RareZero.Multivariate
