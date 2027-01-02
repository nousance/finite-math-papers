module

public import Review.BallsTypicalProof.Taylor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # The integrals: orthogonality on the box, and the Gaussian with the matrix I - J/h -/

noncomputable section
namespace BallsTypical
open Finset BallsFill MeasureTheory
open scoped Classical

/-- Characters on one circle. -/
lemma orth (m : ℤ) : ∫ y in Set.Ioc (-Real.pi) Real.pi, Complex.exp ((y * m : ℝ) * Complex.I) = if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst h; simp; ring
  · have c : (m * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e : ∀ y : ℝ, Complex.exp ((y * m : ℝ) * Complex.I) = Complex.exp ((m * Complex.I) * y) := fun y => by congr 1; push_cast; ring
    simp only [e]
    rw [integral_exp_mul_complex c, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩

variable {K : Type} [Fintype K]

def box (K : Type) [Fintype K] : Measure (K → ℝ) := Measure.pi fun _ => volume.restrict (Set.Ioc (-Real.pi) Real.pi)

lemma box_eq : box K = volume.restrict (Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi) := by
  unfold box; rw [volume_pi, Measure.restrict_pi_pi]

lemma orth_box (m : K → ℤ) : ∫ y, Complex.exp ((∑ k, y k * m k : ℝ) * Complex.I) ∂(box K) = if ∀ k, m k = 0 then ((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card K else 0 := by
  have e : ∀ y : K → ℝ, Complex.exp ((∑ k, y k * m k : ℝ) * Complex.I) = ∏ k, Complex.exp ((y k * m k : ℝ) * Complex.I) := fun y => by
    rw [Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  simp only [e]
  unfold box
  rw [integral_fintype_prod_eq_prod (f := fun k (y : ℝ) => Complex.exp ((y * m k : ℝ) * Complex.I))]
  simp only [orth]
  split_ifs with h
  · rw [prod_congr rfl fun k _ => ite_eq_left (h k), prod_const, card_univ]
  · push Not at h
    obtain ⟨k, hk⟩ := h
    exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

/-- The isotropic Gaussian integral. -/
lemma gauss_int {b : ℝ} (hb : 0 < b) : Integrable (fun y : K → ℝ => Real.exp (-(b * ∑ k, y k ^ 2))) ∧
    ∫ y : K → ℝ, Real.exp (-(b * ∑ k, y k ^ 2)) = Real.sqrt (Real.pi / b) ^ Fintype.card K := by
  have e : ∀ y : K → ℝ, Real.exp (-(b * ∑ k, y k ^ 2)) = ∏ k, Real.exp (-b * y k ^ 2) := fun y => by
    rw [← Real.exp_sum, mul_sum, ← sum_neg_distrib]; congr 1; exact sum_congr rfl fun k _ => by ring
  simp only [e]
  constructor
  · exact Integrable.fintype_prod (f := fun (_ : K) (x : ℝ) => Real.exp (-b * x ^ 2)) fun _ => integrable_exp_neg_mul_sq hb
  · rw [integral_fintype_prod_volume_eq_pow fun x : ℝ => Real.exp (-b * x ^ 2), integral_gaussian]

/-- The determinant of I - J/h, by one more Gaussian variable. -/
lemma gauss_form {V h : ℝ} (hV : 0 < V) (hh : h = Fintype.card K + 1) :
    ∫ y : K → ℝ, Real.exp (-(V * (∑ k, y k ^ 2 - (∑ k, y k) ^ 2 / h) / 2)) = Real.sqrt (2 * Real.pi / V) ^ Fintype.card K * Real.sqrt h := by
  have h0 : 0 < h := by rw [hh]; positivity
  have pp := Real.pi_pos
  set g : (K → ℝ) → ℝ → ℝ := fun y c => Real.exp (-(V / 2 * ∑ k, (y k - c) ^ 2)) * Real.exp (-(V / 2) * c ^ 2) with hg
  have sq : ∀ y c, g y c = Real.exp (-(V * (∑ k, y k ^ 2 - (∑ k, y k) ^ 2 / h) / 2)) * Real.exp (-(V * h / 2) * (c - (∑ k, y k) / h) ^ 2) := fun y c => by
    simp only [hg]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have : ∑ k, (y k - c) ^ 2 = ∑ k, y k ^ 2 - 2 * c * ∑ k, y k + (h - 1) * c ^ 2 := by
      rw [hh, mul_sum, ← sum_sub_distrib]
      have : ((Fintype.card K : ℝ) + 1 - 1) * c ^ 2 = ∑ _k : K, c ^ 2 := by simp
      rw [this, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
    rw [this]; field_simp; ring
  have inner : ∀ y, ∫ c, g y c = Real.exp (-(V * (∑ k, y k ^ 2 - (∑ k, y k) ^ 2 / h) / 2)) * Real.sqrt (2 * Real.pi / (V * h)) := fun y => by
    simp only [sq]
    rw [integral_const_mul, integral_sub_right_eq_self (fun c : ℝ => Real.exp (-(V * h / 2) * c ^ 2)), integral_gaussian]
    congr 2; field_simp
  have shift : ∀ c, ∫ y : K → ℝ, g y c = Real.sqrt (2 * Real.pi / V) ^ Fintype.card K * Real.exp (-(V / 2) * c ^ 2) := fun c => by
    simp only [hg]
    rw [integral_mul_const]
    have := integral_sub_right_eq_self (μ := (volume : Measure (K → ℝ))) (fun y : K → ℝ => Real.exp (-(V / 2 * ∑ k, y k ^ 2))) (fun _ => c)
    simp only [Pi.sub_apply] at this
    rw [this, (gauss_int (K := K) (by positivity : 0 < V / 2)).2]
    congr 3; field_simp
  have int : Integrable (Function.uncurry g) ((volume : Measure (K → ℝ)).prod volume) := by
    have m : AEStronglyMeasurable (Function.uncurry g) ((volume : Measure (K → ℝ)).prod volume) := by
      apply Continuous.aestronglyMeasurable
      simp only [hg, Function.uncurry]; fun_prop
    rw [integrable_prod_iff' m]
    constructor
    · refine Filter.Eventually.of_forall fun c => ?_
      simp only [Function.uncurry, hg]
      refine Integrable.mul_const ?_ _
      have := (gauss_int (K := K) (by positivity : 0 < V / 2)).1.comp_sub_right (fun _ => c)
      simpa using this
    · have : (fun c => ∫ y : K → ℝ, ‖Function.uncurry g (y, c)‖) = fun c => Real.sqrt (2 * Real.pi / V) ^ Fintype.card K * Real.exp (-(V / 2) * c ^ 2) := by
        funext c; rw [← shift c]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [Function.uncurry, hg, Real.norm_eq_abs]
        exact abs_of_pos (by positivity)
      rw [this]
      exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have fub := integral_integral_swap (f := g) int
  simp only [inner, shift] at fub
  rw [integral_mul_const, integral_const_mul, integral_gaussian] at fub
  have s1 : Real.sqrt (2 * Real.pi / (V * h)) * Real.sqrt h = Real.sqrt (Real.pi / (V / 2)) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have s0 : 0 < Real.sqrt (2 * Real.pi / (V * h)) := by positivity
  rw [← s1] at fub
  refine mul_right_cancel₀ s0.ne' (fub.trans (by ring))

end BallsTypical
