module

public import Review.RareZero.Multivariate.MaskEnergy
public import Review.NearFair.Compressible.NetPoint

@[expose] public section

/-!
# The sharp diffuse-tail estimate for Lemma 4.2_Z

The finite retained-energy variance and the proved fair-sign Rogozin
inequality give the required quarter bound at the original parameters
`nu = kappa / (4000 K)`. No normal approximation is an input.
-/

namespace RareZero.Compressible

open Finset Tikhomirov NearFair.Compressible

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem levy_ternary_sum_union {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) (t : ℝ) (T : Finset ι) : ∀ S : Finset ι, Disjoint S T →
      levy (ternaryVec ρ ι) (fun v => ∑ i ∈ S ∪ T, ternaryValue (v i) * x i) t ≤
        levy (ternaryVec ρ ι) (fun v => ∑ i ∈ S, ternaryValue (v i) * x i) t := by
  induction T using Finset.induction_on with
  | empty => intro S _; rw [union_empty]
  | insert k T hk ih =>
    intro S hS
    rw [disjoint_insert_right] at hS
    have hkST : k ∉ S ∪ T := by
      rw [mem_union]
      exact fun h => h.elim hS.1 hk
    have hfun : (fun v : ι → Option Bool =>
        ∑ i ∈ S ∪ insert k T, ternaryValue (v i) * x i) =
        fun v => (∑ i ∈ S ∪ T, ternaryValue (v i) * x i) + ternaryValue (v k) * x k := by
      funext v
      rw [union_insert, sum_insert hkST, add_comm]
    rw [hfun]
    refine le_trans ?_ (ih S hS.2)
    refine levy_piW_add_coord (μ := fun _ : ι => ternary ρ) k (isLaw_ternary hρ0 hρ1)
      (fun v => ∑ i ∈ S ∪ T, ternaryValue (v i) * x i) ?_
      (fun b => ternaryValue b * x k) t
    intro v a
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≠ k := fun h => hkST (by rw [← h]; exact hi)
    rw [Function.update_of_ne hik]

/-- Conditioning on the complementary coordinates cannot increase a
concentration bound for the selected coordinates. -/
theorem ternaryLevy_le_restrict {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) (S : Finset ι) (t : ℝ) :
    ternaryLevy ρ x t ≤ ternaryLevy ρ (restrictTo S x) t := by
  have h := levy_ternary_sum_union hρ0 hρ1 x t (univ \ S) S disjoint_sdiff
  rw [union_sdiff_of_subset (subset_univ S)] at h
  have hf : ternarySum (restrictTo S x) =
      fun v : ι → Option Bool => ∑ i ∈ S, ternaryValue (v i) * x i := by
    funext v
    change (∑ i, ternaryValue (v i) * (if i ∈ S then x i else 0)) = _
    simp [mul_ite, sum_ite_mem]
  change levy (ternaryVec ρ ι) (ternarySum x) t ≤
    levy (ternaryVec ρ ι) (ternarySum (restrictTo S x)) t
  rw [hf]
  exact h

/-- A quantitative diffuse estimate with constants sufficient for the
paper's fixed class-II radius. -/
theorem ternaryLevy_le_diffuse {ρ R t : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 300) (x : ι → ℝ)
    (hR : 0 < R) (ht : t ≤ 2 * R) (hx : ∀ i, |x i| ≤ R)
    (hN : 0 < l2norm x) :
    ternaryLevy ρ x t ≤ 20 * (R / l2norm x) + 30 * (R / l2norm x) ^ 2 := by
  let N : ℝ := l2norm x
  have hN0 : 0 < N := hN
  have hN2 : N ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hρlaw : ρ ≤ 1 := by linarith
  have hq0 : 0 ≤ 1 - ρ := by linarith
  have hq1 : 1 - ρ ≤ 1 := by linarith
  let Good : (ι → Bool) → Prop := fun θ =>
    (81 / 100 : ℝ) * N ^ 2 ≤ Multivariate.maskEnergy x θ
  have hgood (θ : ι → Bool) (hθ : Good θ) :
      levy (bernVec (1 / 2) ι) (fun b => ternarySum x (retainedVector θ b)) t ≤ 20 * (R / N) := by
    have hmasked0 : 0 ≤ l2norm (Multivariate.maskedCoefficients x θ) := Real.sqrt_nonneg _
    have hmasked : 9 / 10 * N ≤ l2norm (Multivariate.maskedCoefficients x θ) := by
      apply (sq_le_sq₀ (by positivity : 0 ≤ 9 / 10 * N) hmasked0).mp
      have hs := Multivariate.l2norm_masked_sq x θ
      change (81 / 100 : ℝ) * N ^ 2 ≤ Multivariate.maskEnergy x θ at hθ
      nlinarith
    have hcoeff : ∀ i, |Multivariate.maskedCoefficients x θ i| ≤ R := by
      intro i
      cases h : θ i <;> simp [Multivariate.maskedCoefficients, h, hR.le, hx i]
    have hscalar := NearFair.TailSmallBall.signLevy_mul_norm_le
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (Multivariate.maskedCoefficients x θ) hR ht hcoeff
    norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, min_self] at hscalar
    have hsqrt : (7 / 10 : ℝ) ≤ Real.sqrt (1 / 2) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hden : 63 / 100 * N ≤
        Real.sqrt (1 / 2) * l2norm (Multivariate.maskedCoefficients x θ) := by
      have h := mul_le_mul hsqrt hmasked (by positivity : 0 ≤ 9 / 10 * N) (Real.sqrt_nonneg _)
      nlinarith
    have hfair := isLaw_bernVec (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) ι
    have hlev : 0 ≤ NearFair.TailSmallBall.signLevy (1 / 2)
        (Multivariate.maskedCoefficients x θ) t := levy_nonneg hfair.nonneg _ _
    have hm := mul_le_mul_of_nonneg_left hden hlev
    have hbound : NearFair.TailSmallBall.signLevy (1 / 2)
        (Multivariate.maskedCoefficients x θ) t ≤ 20 * (R / N) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hN0).mpr
      nlinarith
    simp_rw [ternarySum_retained_eq_signSum]
    exact hbound
  have hmask := isLaw_bernVec hq0 hq1 ι
  have hcontain (θ : ι → Bool) (hθ : ¬Good θ) :
      14 / 75 * N ^ 2 ≤ |Multivariate.maskEnergy x θ - (1 - ρ) * N ^ 2| := by
    change ¬ (81 / 100 : ℝ) * N ^ 2 ≤ Multivariate.maskEnergy x θ at hθ
    have hθ' := lt_of_not_ge hθ
    have hmul := mul_le_mul_of_nonneg_right hρ1 (sq_nonneg N)
    have habs := neg_le_abs (Multivariate.maskEnergy x θ - (1 - ρ) * N ^ 2)
    nlinarith
  have hCheb := Tikhomirov.Rounding.prob_abs_ge_le hmask.nonneg
    (fun θ => Multivariate.maskEnergy x θ - (1 - ρ) * N ^ 2)
    (by positivity : 0 < 14 / 75 * N ^ 2)
  have hvar := Multivariate.maskEnergy_variance_le hq0 hq1 hR.le x hx
  rw [← hN2] at hvar
  have hbad : prob (bernVec (1 - ρ) ι) (fun θ => ¬Good θ) ≤ 30 * (R / N) ^ 2 := by
    calc prob (bernVec (1 - ρ) ι) (fun θ => ¬Good θ)
        ≤ prob (bernVec (1 - ρ) ι) (fun θ =>
            14 / 75 * N ^ 2 ≤ |Multivariate.maskEnergy x θ - (1 - ρ) * N ^ 2|) :=
          prob_mono hmask.nonneg hcontain
      _ ≤ (∑ θ, bernVec (1 - ρ) ι θ *
          (Multivariate.maskEnergy x θ - (1 - ρ) * N ^ 2) ^ 2) / (14 / 75 * N ^ 2) ^ 2 := hCheb
      _ ≤ (R ^ 2 * N ^ 2) / (14 / 75 * N ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = (5625 / 196 : ℝ) * (R / N) ^ 2 := by field_simp; ring
      _ ≤ 30 * (R / N) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hmix := ternaryLevy_le_good_sign_mask hρ0 hρlaw x t Good hgood
  have hbad0 := hmask.prob_nonneg (fun θ => ¬Good θ)
  have hproduct := mul_nonneg (show 0 ≤ 20 * (R / N) by positivity) hbad0
  change ternaryLevy ρ x t ≤ 20 * (R / N) + 30 * (R / N) ^ 2
  nlinarith only [hmix, hbad, hproduct]

/-- The class-II tail bound at precisely the note's original parameters. -/
theorem classII_tail_le_quarter {ρ K κ ν : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 300)
    (hK : 1 ≤ K) (hκ : 0 < κ) (hν : ν = κ / (4000 * K))
    (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 48 * K * ν)
    (hwn : κ - 2 * ν ≤ l2norm w) :
    ternaryLevy ρ w (22 * K * ν) ≤ 1 / 4 := by
  have hK0 : 0 < K := by linarith
  have hν0 : 0 < ν := by rw [hν]; positivity
  have hKν : K * ν = κ / 4000 := by rw [hν]; field_simp
  have hνsmall : ν ≤ κ / 4000 := by
    calc ν = 1 * ν := (one_mul _).symm
      _ ≤ K * ν := mul_le_mul_of_nonneg_right hK hν0.le
      _ = κ / 4000 := hKν
  have hwn0 : 0 < l2norm w := by linarith
  have hr0 : 0 ≤ 48 * K * ν / l2norm w := by positivity
  have hr1 : 48 * K * ν / l2norm w ≤ 24 / 1999 := by
    apply (div_le_iff₀ hwn0).mpr
    nlinarith only [hKν, hνsmall, hwn]
  have hmain := ternaryLevy_le_diffuse hρ0 hρ1 w
    (by positivity : 0 < 48 * K * ν)
    (by nlinarith [mul_pos hK0 hν0] : 22 * K * ν ≤ 2 * (48 * K * ν)) hw hwn0
  have hs := (sq_le_sq₀ hr0 (by norm_num : (0 : ℝ) ≤ 24 / 1999)).mpr hr1
  nlinarith

end
end RareZero.Compressible
