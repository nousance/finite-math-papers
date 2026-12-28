module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! # Random rectangles correlated with an inner product -/

noncomputable section
namespace FiniteMath.SymmForms
open Finset MeasureTheory ProbabilityTheory

variable {r : ℕ}

/-- The standard Gaussian law on `ℝ^r`. -/
def gauss (r : ℕ) : Measure (Fin r → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (gauss r) := by unfold gauss; infer_instance

theorem int_exp (z : Fin r → ℝ) : Integrable (fun g => Complex.exp (((g ⬝ᵥ z : ℝ) : ℂ) * Complex.I)) (gauss r) := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun g => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold dotProduct; fun_prop
  · rw [Complex.norm_exp_ofReal_mul_I]

theorem char (z : Fin r → ℝ) : ∫ g, Complex.exp (((g ⬝ᵥ z : ℝ) : ℂ) * Complex.I) ∂(gauss r) =
    ((Real.exp (-(z ⬝ᵥ z)/2) : ℝ) : ℂ) := by
  have h1 : ∀ g : Fin r → ℝ, Complex.exp (((g ⬝ᵥ z : ℝ) : ℂ) * Complex.I) =
      ∏ k, Complex.exp ((z k : ℂ) * (g k : ℂ) * Complex.I) := by
    intro g
    rw [← Complex.exp_sum, ← sum_mul]
    congr 2
    unfold dotProduct
    push_cast
    exact sum_congr rfl fun k _ => mul_comm _ _
  simp_rw [h1]
  unfold gauss
  rw [integral_fintype_prod_eq_prod (f := fun k (x : ℝ) => Complex.exp ((z k : ℂ) * (x : ℂ) * Complex.I))]
  have h2 : ∀ k, ∫ x, Complex.exp ((z k : ℂ) * (x : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
      Complex.exp (-((z k : ℂ)^2)/2) := by
    intro k
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1; simp; ring
  simp_rw [h2]
  rw [← Complex.exp_sum, Complex.ofReal_exp]
  congr 1
  unfold dotProduct
  push_cast
  rw [neg_div, sum_div, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem cos_mean (z : Fin r → ℝ) : ∫ g, Real.cos (g ⬝ᵥ z) ∂(gauss r) = Real.exp (-(z ⬝ᵥ z)/2) := by
  have h := congrArg Complex.re (char z)
  rw [Complex.ofReal_re, ← RCLike.re_eq_complex_re, ← integral_re (int_exp z)] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  exact (Complex.exp_ofReal_mul_I_re _).symm

theorem sin_mean (z : Fin r → ℝ) : ∫ g, Real.sin (g ⬝ᵥ z) ∂(gauss r) = 0 := by
  have h := congrArg Complex.im (char z)
  rw [Complex.ofReal_im, ← RCLike.im_eq_complex_im, ← integral_im (int_exp z)] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  exact (Complex.exp_ofReal_mul_I_im _).symm

/-- The weight of a vector `x`, `|x| ≤ 1`, for the Gaussian vector `g`. -/
def wt (x g : Fin r → ℝ) : ℝ := (1 + Real.exp ((x ⬝ᵥ x - 1)/2) * Real.sin (g ⬝ᵥ x))/2

theorem wt_mem {x : Fin r → ℝ} (hx : x ⬝ᵥ x ≤ 1) (g : Fin r → ℝ) : 0 ≤ wt x g ∧ wt x g ≤ 1 := by
  have h1 : Real.exp ((x ⬝ᵥ x - 1)/2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.exp_pos ((x ⬝ᵥ x - 1)/2)
  have h3 : |Real.exp ((x ⬝ᵥ x - 1)/2) * Real.sin (g ⬝ᵥ x)| ≤ 1 := by
    rw [abs_mul, abs_of_pos h2]
    exact mul_le_one₀ h1 (abs_nonneg _) (Real.abs_sin_le_one _)
  have := abs_le.1 h3
  unfold wt; constructor <;> linarith

theorem int_cos (z : Fin r → ℝ) : Integrable (fun g => Real.cos (g ⬝ᵥ z)) (gauss r) :=
  Integrable.of_bound (C := 1) (by apply Continuous.aestronglyMeasurable; unfold dotProduct; fun_prop)
    (Filter.Eventually.of_forall fun g => Real.abs_cos_le_one _)

theorem int_sin (z : Fin r → ℝ) : Integrable (fun g => Real.sin (g ⬝ᵥ z)) (gauss r) :=
  Integrable.of_bound (C := 1) (by apply Continuous.aestronglyMeasurable; unfold dotProduct; fun_prop)
    (Filter.Eventually.of_forall fun g => Real.abs_sin_le_one _)

/-- The mean of the product of two weights. -/
def pr (a : ℝ) : ℝ := (1 + Real.exp (-1) * Real.sinh a)/4

theorem wt_prod (x y g : Fin r → ℝ) : wt x g * wt y g =
    1/4 + Real.exp ((x ⬝ᵥ x - 1)/2)/4 * Real.sin (g ⬝ᵥ x) + Real.exp ((y ⬝ᵥ y - 1)/2)/4 * Real.sin (g ⬝ᵥ y) +
      Real.exp ((x ⬝ᵥ x - 1)/2) * Real.exp ((y ⬝ᵥ y - 1)/2)/8 * Real.cos (g ⬝ᵥ (x-y)) -
      Real.exp ((x ⬝ᵥ x - 1)/2) * Real.exp ((y ⬝ᵥ y - 1)/2)/8 * Real.cos (g ⬝ᵥ (x+y)) := by
  rw [dotProduct_sub, dotProduct_add, Real.cos_sub, Real.cos_add]
  unfold wt; ring

theorem int_wt (x y : Fin r → ℝ) : Integrable (fun g => wt x g * wt y g) (gauss r) := by
  simp_rw [wt_prod]
  exact ((((integrable_const _).add ((int_sin x).const_mul _)).add ((int_sin y).const_mul _)).add
    ((int_cos _).const_mul _)).sub ((int_cos _).const_mul _)

theorem wt_mean (x y : Fin r → ℝ) : ∫ g, wt x g * wt y g ∂(gauss r) = pr (x ⬝ᵥ y) := by
  simp_rw [wt_prod]
  have i1 := integrable_const (μ := gauss r) (1/4:ℝ)
  have i2 := (int_sin x).const_mul (Real.exp ((x ⬝ᵥ x - 1)/2)/4)
  have i3 := (int_sin y).const_mul (Real.exp ((y ⬝ᵥ y - 1)/2)/4)
  have i4 := (int_cos (x-y)).const_mul (Real.exp ((x ⬝ᵥ x - 1)/2) * Real.exp ((y ⬝ᵥ y - 1)/2)/8)
  have i5 := (int_cos (x+y)).const_mul (Real.exp ((x ⬝ᵥ x - 1)/2) * Real.exp ((y ⬝ᵥ y - 1)/2)/8)
  have j2 : Integrable (fun g : Fin r → ℝ => 1/4 + Real.exp ((x ⬝ᵥ x - 1)/2)/4 * Real.sin (g ⬝ᵥ x)) (gauss r) :=
    i1.add i2
  have j3 : Integrable (fun g : Fin r → ℝ => 1/4 + Real.exp ((x ⬝ᵥ x - 1)/2)/4 * Real.sin (g ⬝ᵥ x) +
    Real.exp ((y ⬝ᵥ y - 1)/2)/4 * Real.sin (g ⬝ᵥ y)) (gauss r) := j2.add i3
  have j4 : Integrable (fun g : Fin r → ℝ => 1/4 + Real.exp ((x ⬝ᵥ x - 1)/2)/4 * Real.sin (g ⬝ᵥ x) +
    Real.exp ((y ⬝ᵥ y - 1)/2)/4 * Real.sin (g ⬝ᵥ y) +
      Real.exp ((x ⬝ᵥ x - 1)/2) * Real.exp ((y ⬝ᵥ y - 1)/2)/8 * Real.cos (g ⬝ᵥ (x-y))) (gauss r) := j3.add i4
  rw [integral_sub j4 i5, integral_add j3 i4, integral_add j2 i3, integral_add i1 i2]
  simp only [integral_const_mul, sin_mean, cos_mean, integral_const, probReal_univ, smul_eq_mul]
  unfold pr
  rw [Real.sinh_eq]
  have e1 : Real.exp ((x ⬝ᵥ x - 1)/2) * Real.exp ((y ⬝ᵥ y - 1)/2) * Real.exp (-((x-y) ⬝ᵥ (x-y))/2) =
      Real.exp (-1) * Real.exp (x ⬝ᵥ y) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x]; ring
  have e2 : Real.exp ((x ⬝ᵥ x - 1)/2) * Real.exp ((y ⬝ᵥ y - 1)/2) * Real.exp (-((x+y) ⬝ᵥ (x+y))/2) =
      Real.exp (-1) * Real.exp (-(x ⬝ᵥ y)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]; ring
  linear_combination e1/8 - e2/8

variable {I J : Type} [Fintype I] [Fintype J]

theorem one_step (x : I → Fin r → ℝ) (y : J → Fin r → ℝ) (hx : ∀ i, x i ⬝ᵥ x i ≤ 1)
    (hy : ∀ j, y j ⬝ᵥ y j ≤ 1) (W : I → J → ℝ) :
    ∃ (a : I → ℝ) (b : J → ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ (∀ j, 0 ≤ b j ∧ b j ≤ 1) ∧
      ∑ i, ∑ j, W i j * pr (x i ⬝ᵥ y j) ≤ ∑ i, ∑ j, W i j * (a i * b j) := by
  have hint : ∀ i j, Integrable (fun g => W i j * (wt (x i) g * wt (y j) g)) (gauss r) :=
    fun i j => (int_wt _ _).const_mul _
  obtain ⟨g, hg⟩ := exists_integral_le (μ := gauss r)
    (f := fun g => ∑ i, ∑ j, W i j * (wt (x i) g * wt (y j) g))
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j)
  refine ⟨fun i => wt (x i) g, fun j => wt (y j) g, fun i => wt_mem (hx i) g, fun j => wt_mem (hy j) g, ?_⟩
  refine le_trans (le_of_eq ?_) hg
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, wt_mean]

theorem many_steps (x : I → Fin r → ℝ) (y : J → Fin r → ℝ) (hx : ∀ i, x i ⬝ᵥ x i ≤ 1)
    (hy : ∀ j, y j ⬝ᵥ y j ≤ 1) (m : ℕ) : ∀ (W : I → J → ℝ),
    ∃ (a : I → ℝ) (b : J → ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ (∀ j, 0 ≤ b j ∧ b j ≤ 1) ∧
      ∑ i, ∑ j, W i j * pr (x i ⬝ᵥ y j)^m ≤ ∑ i, ∑ j, W i j * (a i * b j) := by
  induction m with
  | zero => exact fun W => ⟨fun _ => 1, fun _ => 1, by simp, by simp, by simp⟩
  | succ m ih =>
    intro W
    obtain ⟨a, b, ha, hb, h⟩ := ih fun i j => W i j * pr (x i ⬝ᵥ y j)
    obtain ⟨a', b', ha', hb', h'⟩ := one_step x y hx hy fun i j => W i j * (a i * b j)
    refine ⟨fun i => a i * a' i, fun j => b j * b' j,
      fun i => ⟨mul_nonneg (ha i).1 (ha' i).1, mul_le_one₀ (ha i).2 (ha' i).1 (ha' i).2⟩,
      fun j => ⟨mul_nonneg (hb j).1 (hb' j).1, mul_le_one₀ (hb j).2 (hb' j).1 (hb' j).2⟩, ?_⟩
    calc _ = ∑ i, ∑ j, W i j * pr (x i ⬝ᵥ y j) * pr (x i ⬝ᵥ y j)^m :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ ≤ _ := h
      _ = ∑ i, ∑ j, W i j * (a i * b j) * pr (x i ⬝ᵥ y j) :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ ≤ _ := h'
      _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem vertex (v a : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    ∃ A : Finset I, ∑ i, a i * v i ≤ ∑ i ∈ A, v i := by
  classical
  refine ⟨univ.filter fun i => 0 ≤ v i, ?_⟩
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · nlinarith [(ha i).2]
  · nlinarith [(ha i).1]

/-- A rectangle at least as good as the mean of the `m`-fold intersection. -/
theorem rectangle (x : I → Fin r → ℝ) (y : J → Fin r → ℝ) (hx : ∀ i, x i ⬝ᵥ x i ≤ 1)
    (hy : ∀ j, y j ⬝ᵥ y j ≤ 1) (m : ℕ) (W : I → J → ℝ) :
    ∃ (A : Finset I) (B : Finset J), ∑ i, ∑ j, W i j * pr (x i ⬝ᵥ y j)^m ≤ ∑ i ∈ A, ∑ j ∈ B, W i j := by
  obtain ⟨a, b, ha, hb, h⟩ := many_steps x y hx hy m W
  obtain ⟨A, hA⟩ := vertex (fun i => ∑ j, W i j * b j) a ha
  obtain ⟨B, hB⟩ := vertex (fun j => ∑ i ∈ A, W i j) b hb
  refine ⟨A, B, h.trans ?_⟩
  calc _ = ∑ i, a i * ∑ j, W i j * b j := by
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := hA
    _ = ∑ j, b j * ∑ i ∈ A, W i j := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := hB
    _ = _ := sum_comm

end FiniteMath.SymmForms
