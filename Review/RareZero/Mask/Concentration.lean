module

public import Review.RareZero.Mask.Decomposition

@[expose] public section

/-!
# Concentration transference under independent zero deletion

These theorems formalize the probabilistic inequality in §2 of the
rare-zero proof. Taking a supremum over centers happens after fixing the
mask, so a mask-dependent translation is allowed. In particular, no
comparison between the concentrations of two unrelated unconditional sums
is assumed.
-/

namespace RareZero

open Finset Tikhomirov
open FiniteMath.NearFair.Analytic

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With a fixed zero mask, the sign-to-bit conversion divides the radius
by two. This exact identity holds even at negative radii. -/
theorem levy_retainedVector (x : ι → ℝ) (θ : ι → Bool) (t : ℝ) :
    levy (bernVec (1 / 2) ι) (fun b => ternarySum x (retainedVector θ b)) t =
      levy (bernVec (1 / 2) ι) (fun b => bsum x (fun i => b i && θ i)) (t / 2) := by
  have hfun : (fun b => ternarySum x (retainedVector θ b)) =
      fun b => 2 * bsum x (fun i => b i && θ i) +
        -(∑ i, if θ i then x i else 0) := by
    funext b
    rw [ternarySum_retainedVector, sub_eq_add_neg]
  rw [hfun, levy_add_const]
  have hscale := levy_const_mul (bernVec (1 / 2) ι)
    (fun b => bsum x (fun i => b i && θ i)) (c := 2) (by norm_num) (t / 2)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show (2 : ℝ) * (t / 2) = t by ring] at hscale
  exact hscale

/-- The concentration of the actual ternary sum is bounded by the
average of the concentrations of its retained fair-bit sums. -/
theorem ternaryLevy_le_retained_half {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) (t : ℝ) :
    ternaryLevy ρ x t ≤
      ∑ θ, bernVec (1 - ρ) ι θ *
        levy (bernVec (1 / 2) ι) (fun b => bsum x (fun i => b i && θ i)) (t / 2) := by
  have hmask := isLaw_bernVec (sub_nonneg.mpr hρ1) (by linarith : 1 - ρ ≤ 1) ι
  refine levy_le fun lam => ?_
  rw [prob_ternary_retained]
  apply sum_le_sum
  intro θ _
  apply mul_le_mul_of_nonneg_left _ (hmask.nonneg θ)
  exact (prob_le_levy _ _ t lam).trans_eq (levy_retainedVector x θ t)

/-- The weaker same-radius form used by the existing fair-bit lattice
count. Its only extra hypothesis is nonnegativity of the radius. -/
theorem ternaryLevy_le_retained {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ternaryLevy ρ x t ≤
      ∑ θ, bernVec (1 - ρ) ι θ *
        levy (bernVec (1 / 2) ι) (fun b => bsum x (fun i => b i && θ i)) t := by
  have hmask := isLaw_bernVec (sub_nonneg.mpr hρ1) (by linarith : 1 - ρ ≤ 1) ι
  have hfair := isLaw_bernVec (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) ι
  refine (ternaryLevy_le_retained_half hρ0 hρ1 x t).trans (sum_le_sum fun θ _ => ?_)
  exact mul_le_mul_of_nonneg_left
    (levy_mono hfair.nonneg _ (by linarith : t / 2 ≤ t)) (hmask.nonneg θ)

/-- The fair-bit sum over coordinates outside the deletion mask. -/
def deletedBitSum (x : ι → ℝ) (d b : ι → Bool) : ℝ :=
  bsum x (fun i => b i && !(d i))

omit [DecidableEq ι] in
theorem deletedBitSum_eq_sum (x : ι → ℝ) (d b : ι → Bool) :
    deletedBitSum x d b = ∑ i ∈ univ.filter (fun i => d i = false), bit (b i) * x i := by
  rw [deletedBitSum, bsum_thinned]
  congr 1

/-- Equation (2.1) with true bits denoting `F`, the deleted coordinates. -/
theorem ternaryLevy_le_deleted_half {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) (t : ℝ) :
    ternaryLevy ρ x t ≤
      ∑ d, bernVec ρ ι d * levy (bernVec (1 / 2) ι) (deletedBitSum x d) (t / 2) := by
  have h := ternaryLevy_le_retained_half hρ0 hρ1 x t
  rwa [← expect_bernVec_not ρ (fun θ =>
    levy (bernVec (1 / 2) ι) (fun b => bsum x (fun i => b i && θ i)) (t / 2))] at h

theorem ternaryLevy_le_deleted {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ternaryLevy ρ x t ≤
      ∑ d, bernVec ρ ι d * levy (bernVec (1 / 2) ι) (deletedBitSum x d) t := by
  have h := ternaryLevy_le_retained hρ0 hρ1 x ht
  rwa [← expect_bernVec_not ρ (fun θ =>
    levy (bernVec (1 / 2) ι) (fun b => bsum x (fun i => b i && θ i)) t)] at h

/-- The centered event version of the sharp half-radius inequality. -/
theorem prob_ternarySum_le_deleted_half {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) (t lam : ℝ) :
    prob (ternaryVec ρ ι) (fun v => |ternarySum x v - lam| ≤ t) ≤
      ∑ d, bernVec ρ ι d * levy (bernVec (1 / 2) ι) (deletedBitSum x d) (t / 2) :=
  (prob_le_levy _ _ _ _).trans (ternaryLevy_le_deleted_half hρ0 hρ1 x t)

/-- Bad-mask probability is an additive error for each fixed vector.
There is no assumption about a lattice-point exceptional fraction here. -/
theorem ternaryLevy_le_good_mask_add_bad {ρ u : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hu : 0 ≤ u) (x : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (Good : (ι → Bool) → Prop)
    (hgood : ∀ θ, Good θ →
      levy (bernVec (1 / 2) ι) (fun b => bsum x (fun i => b i && θ i)) t ≤ u) :
    ternaryLevy ρ x t ≤ u + prob (bernVec (1 - ρ) ι) (fun θ => ¬Good θ) := by
  classical
  have hmask := isLaw_bernVec (sub_nonneg.mpr hρ1) (by linarith : 1 - ρ ≤ 1) ι
  have hfair := isLaw_bernVec (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) ι
  calc ternaryLevy ρ x t
      ≤ ∑ θ, bernVec (1 - ρ) ι θ *
          levy (bernVec (1 / 2) ι) (fun b => bsum x (fun i => b i && θ i)) t :=
        ternaryLevy_le_retained hρ0 hρ1 x ht
    _ ≤ ∑ θ, bernVec (1 - ρ) ι θ * (u + ind (¬Good θ)) := by
      refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hmask.nonneg θ)
      by_cases hθ : Good θ
      · simpa [ind, hθ] using hgood θ hθ
      · have hle := hfair.levy_le_one (fun b => bsum x (fun i => b i && θ i)) t
        simp only [ind, hθ, not_false_eq_true, ite_true]
        linarith
    _ = u + prob (bernVec (1 - ρ) ι) (fun θ => ¬Good θ) := by
      simp_rw [mul_add]
      rw [sum_add_distrib, ← sum_mul, hmask.sum_one, one_mul]
      rfl

/-- The same mixture inequality before converting retained signs to bits. -/
theorem ternaryLevy_le_retained_signs {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) (t : ℝ) :
    ternaryLevy ρ x t ≤
      ∑ θ, bernVec (1 - ρ) ι θ *
        levy (bernVec (1 / 2) ι) (fun b => ternarySum x (retainedVector θ b)) t := by
  have hmask := isLaw_bernVec (sub_nonneg.mpr hρ1) (by linarith : 1 - ρ ≤ 1) ι
  refine levy_le fun lam => ?_
  rw [prob_ternary_retained]
  exact sum_le_sum fun θ _ =>
    mul_le_mul_of_nonneg_left (prob_le_levy _ _ _ _) (hmask.nonneg θ)

/-- Keeping the good-mask probability gives the sharper error multiplier
`1-u`. This form is useful for one or three prescribed large coordinates. -/
theorem ternaryLevy_le_good_sign_mask {ρ u : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : ι → ℝ) (t : ℝ) (Good : (ι → Bool) → Prop)
    (hgood : ∀ θ, Good θ →
      levy (bernVec (1 / 2) ι) (fun b => ternarySum x (retainedVector θ b)) t ≤ u) :
    ternaryLevy ρ x t ≤
      u + (1 - u) * prob (bernVec (1 - ρ) ι) (fun θ => ¬Good θ) := by
  classical
  have hmask := isLaw_bernVec (sub_nonneg.mpr hρ1) (by linarith : 1 - ρ ≤ 1) ι
  have hfair := isLaw_bernVec (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) ι
  calc ternaryLevy ρ x t
      ≤ ∑ θ, bernVec (1 - ρ) ι θ *
          levy (bernVec (1 / 2) ι) (fun b => ternarySum x (retainedVector θ b)) t :=
        ternaryLevy_le_retained_signs hρ0 hρ1 x t
    _ ≤ ∑ θ, bernVec (1 - ρ) ι θ * (u + (1 - u) * ind (¬Good θ)) := by
      refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hmask.nonneg θ)
      by_cases hθ : Good θ
      · simpa [ind, hθ] using hgood θ hθ
      · have hle := hfair.levy_le_one (fun b => ternarySum x (retainedVector θ b)) t
        simpa [ind, hθ] using hle
    _ = u + (1 - u) * prob (bernVec (1 - ρ) ι) (fun θ => ¬Good θ) := by
      simp_rw [mul_add]
      rw [sum_add_distrib, ← sum_mul, hmask.sum_one, one_mul]
      congr 1
      unfold prob
      rw [mul_sum]
      apply sum_congr rfl
      intro θ _
      ring

end

end RareZero
