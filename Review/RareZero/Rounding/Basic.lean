module

public import Review.Tikhomirov.Rounding.Round

@[expose] public section

/-!
# Randomized rounding with bounded real coefficients

The rounding bits retain the original product law. The coefficients may have
an arbitrary finite law; only their pointwise bound by one is needed.
-/

namespace RareZero.Rounding

open Finset Tikhomirov Tikhomirov.Rounding

noncomputable section

variable {n : ℕ}

def linearSum (c y : Fin n → ℝ) : ℝ := ∑ i, c i * y i

theorem linearSum_const_mul (c y : Fin n → ℝ) (a : ℝ) :
    linearSum c (fun i => a * y i) = a * linearSum c y := by
  unfold linearSum
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

def coefficientLevy {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (coeff : Ω → Fin n → ℝ) (y : Fin n → ℝ) (t : ℝ) : ℝ :=
  levy μ (fun v => linearSum (coeff v) y) t

theorem coefficientLevy_nonneg {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsLaw μ) (coeff : Ω → Fin n → ℝ) (y : Fin n → ℝ) (t : ℝ) :
    0 ≤ coefficientLevy μ coeff y t := levy_nonneg hμ.nonneg _ _

theorem coefficientLevy_le_one {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsLaw μ) (coeff : Ω → Fin n → ℝ) (y : Fin n → ℝ) (t : ℝ) :
    coefficientLevy μ coeff y t ≤ 1 := hμ.levy_le_one _ _

theorem coefficientLevy_mono {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsLaw μ) (coeff : Ω → Fin n → ℝ) (y : Fin n → ℝ)
    {s t : ℝ} (h : s ≤ t) : coefficientLevy μ coeff y s ≤ coefficientLevy μ coeff y t :=
  levy_mono hμ.nonneg _ h

theorem exists_pos_weight {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ) :
    ∃ v, 0 < μ v := by
  by_contra h
  have hall : ∀ v, μ v ≤ 0 := by simpa only [not_exists, not_lt] using h
  have hs : (∑ v, μ v) ≤ 0 := sum_nonpos fun v _ => hall v
  rw [hμ.sum_one] at hs
  norm_num at hs

theorem coefficientLevy_pos {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsLaw μ) (coeff : Ω → Fin n → ℝ) (y : Fin n → ℝ)
    {t : ℝ} (ht : 0 ≤ t) : 0 < coefficientLevy μ coeff y t := by
  obtain ⟨v, hv⟩ := exists_pos_weight hμ
  exact hv.trans_le (weight_le_levy hμ.nonneg (fun w => linearSum (coeff w) y) ht v)

theorem sum_bern_dev_sq_le (a c : ℝ) (hc : |c| ≤ 1) :
    ∑ b, bern (Int.fract a) b * (c * dev a b) ^ 2 ≤ 1 / 4 := by
  have h0 := Int.fract_nonneg a
  have h1 := (Int.fract_lt_one a).le
  have hc2 : c ^ 2 ≤ 1 := by rwa [sq_le_one_iff_abs_le_one]
  have he : (∑ b, bern (Int.fract a) b * (c * dev a b) ^ 2) =
      c ^ 2 * (Int.fract a * (1 - Int.fract a)) := by
    rw [Fintype.sum_bool, bern_true, bern_false]
    simp only [dev, bit_true, bit_false]
    ring
  rw [he]
  calc
    _ ≤ 1 * (Int.fract a * (1 - Int.fract a)) :=
      mul_le_mul_of_nonneg_right hc2 (mul_nonneg h0 (sub_nonneg.mpr h1))
    _ ≤ 1 / 4 := by nlinarith [sq_nonneg (Int.fract a - 1 / 2)]

theorem linearSum_sub_rnd (y c : Fin n → ℝ) (ω : Fin n → Bool) :
    linearSum c y - linearSum c (fun i => (rnd y ω i : ℝ)) =
      ∑ i, c i * dev (y i) (ω i) := by
  unfold linearSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sub_rnd]
  ring

/-- The only place where the coefficient bound enters the rounding proof. -/
theorem sum_rndW_sq_le (y c : Fin n → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    ∑ ω, rndW y ω *
      (linearSum c y - linearSum c (fun i => (rnd y ω i : ℝ))) ^ 2 ≤ (n : ℝ) / 4 := by
  have he : (∑ ω, rndW y ω *
      (linearSum c y - linearSum c (fun i => (rnd y ω i : ℝ))) ^ 2) =
      ∑ ω : Fin n → Bool, piW (fun i => bern (Int.fract (y i))) ω *
        (∑ i, c i * dev (y i) (ω i)) ^ 2 :=
    sum_congr rfl fun ω _ => by rw [linearSum_sub_rnd]; rfl
  rw [he, sum_piW_sq_sum (μ := fun i : Fin n => bern (Int.fract (y i)))
    (fun _ => sum_bern _) (fun i b => c i * dev (y i) b)
    (fun i => sum_bern_dev (y i) (c i))]
  calc
    _ ≤ ∑ _i : Fin n, (1 / 4 : ℝ) :=
      sum_le_sum fun i _ => sum_bern_dev_sq_le (y i) (c i) (hc i)
    _ = (n : ℝ) / 4 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem prob_rnd_far_le (y c : Fin n → ℝ) (hc : ∀ i, |c i| ≤ 1)
    {w : ℝ} (hw : 0 < w) :
    prob (rndW y) (fun ω => w ≤
      |linearSum c y - linearSum c (fun i => (rnd y ω i : ℝ))|) ≤
        (n : ℝ) / (4 * w ^ 2) := by
  refine (prob_abs_ge_le (isLaw_rndW y).nonneg _ hw).trans ?_
  rw [← div_div]
  exact div_le_div_of_nonneg_right (sum_rndW_sq_le y c hc) (pow_pos hw 2).le

theorem prob_rnd_near_le (y c : Fin n → ℝ) (hc : ∀ i, |c i| ≤ 1)
    (lam : ℝ) {t s : ℝ} (ht : 0 < t) (hs : 2 * t ≤ s)
    (hu : s < |linearSum c y - lam|) :
    prob (rndW y) (fun ω => |linearSum c (fun i => (rnd y ω i : ℝ)) - lam| ≤ t) ≤
      (n : ℝ) / s ^ 2 := by
  have hs0 : 0 < s / 2 := by linarith
  refine (prob_mono (isLaw_rndW y).nonneg fun ω hω => ?_).trans
    ((prob_rnd_far_le y c hc hs0).trans (le_of_eq ?_))
  · have h := abs_sub_le (linearSum c y) (linearSum c (fun i => (rnd y ω i : ℝ))) lam
    linarith
  · congr 1
    ring

end
end RareZero.Rounding
