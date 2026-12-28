module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Phases on the circle

The Fourier factor of one bit is at most exp(-pq(1-cos)), the transform of a
difference of two Poisson variables. Here are the one-dimensional integrals. -/

noncomputable section
namespace MarginCost
open Finset MeasureTheory
open scoped Real

abbrev T := UnitAddCircle

/-- The standard character of the circle of length one. -/
def e (x : T) : ℂ := (AddCircle.toCircle x : ℂ)

/-- The modulus of the Fourier factor of one bit. -/
def K (p : ℝ) (x : T) : ℝ := ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * e x‖

@[fun_prop] lemma continuous_e : Continuous e :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

@[fun_prop] lemma continuous_K (p : ℝ) : Continuous (K p) := by unfold K; fun_prop

lemma e_add (x y : T) : e (x + y) = e x * e y := by
  simp [e, AddCircle.toCircle_add]

lemma e_norm (x : T) : ‖e x‖ = 1 := by simp [e]

lemma e_coe (x : ℝ) : e (x : T) = Complex.exp ((2 * π * x : ℝ) * Complex.I) := by
  simp [e, AddCircle.toCircle_apply_mk, Circle.coe_exp]

lemma e_re (x : ℝ) : (e (x : T)).re = Real.cos (2 * π * x) := by
  rw [e_coe, Complex.exp_ofReal_mul_I_re]

lemma e_re_le (x : T) : (e x).re ≤ 1 := by
  have := Complex.re_le_norm (e x); rwa [e_norm] at this

instance : IsProbabilityMeasure (volume : Measure T) := ⟨UnitAddCircle.measure_univ⟩

lemma integrable_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopologyEither X E]
    {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma K_sq (p : ℝ) (x : T) : K p x ^ 2 = 1 - 2 * (p * (1 - p)) * (1 - (e x).re) := by
  have h : (e x).re * (e x).re + (e x).im * (e x).im = 1 := by
    have := e_norm x
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, this]; norm_num
  unfold K
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.add_im, Complex.mul_im, add_zero, zero_add]
  linear_combination p ^ 2 * h

lemma K_nonneg (p : ℝ) (x : T) : 0 ≤ K p x := norm_nonneg _

lemma K_le (p : ℝ) (x : T) :
    K p x ≤ Real.exp (-(p * (1 - p) * (1 - (e x).re))) := by
  rw [← abs_of_nonneg (K_nonneg p x), ← abs_of_pos (Real.exp_pos _)]
  apply sq_le_sq.1
  rw [K_sq, ← Real.exp_natCast_mul]
  have := Real.add_one_le_exp (-(2 * (p * (1 - p)) * (1 - (e x).re)))
  calc _ ≤ _ := by linarith
    _ ≤ _ := this
    _ = _ := by congr 1; push_cast; ring

/-- The one-dimensional integral. -/
def J (w : ℝ) : ℝ := ∫ x : T, Real.exp (-(w * (1 - (e x).re)))

lemma J_eq (w : ℝ) :
    J w = ∫ x in (-(1 / 2 : ℝ))..(1 / 2), Real.exp (-(w * (1 - Real.cos (2 * π * x)))) := by
  unfold J
  rw [← UnitAddCircle.intervalIntegral_preimage (-(1 / 2))]
  norm_num [e_re]

lemma J_nonneg (w : ℝ) : 0 ≤ J w := integral_nonneg fun _ => (Real.exp_pos _).le

/-- A crude lower bound for the average over one phase. -/
lemma J_lower {w : ℝ} (hw : 0 ≤ w) : Real.exp (-8) / 2 / (1 + w) ≤ J w := by
  rw [J_eq]
  set d := 1 / (2 * (1 + w)) with hd
  have h1 : 0 < 1 + w := by linarith
  have d0 : 0 < d := by positivity
  have d1 : d ≤ 1 / 2 := by
    rw [hd]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have cont : Continuous fun x : ℝ => Real.exp (-(w * (1 - Real.cos (2 * π * x)))) := by fun_prop
  calc Real.exp (-8) / 2 / (1 + w) = ∫ _x in (0 : ℝ)..d, Real.exp (-8) := by
        rw [intervalIntegral.integral_const, hd]; simp; field_simp
    _ ≤ ∫ x in (0 : ℝ)..d, Real.exp (-(w * (1 - Real.cos (2 * π * x)))) := by
        apply intervalIntegral.integral_mono_on d0.le (by simp) (cont.intervalIntegrable _ _)
        intro x hx
        apply Real.exp_le_exp.2
        have c := Real.one_sub_sq_div_two_le_cos (x := 2 * π * x)
        have a : w * (1 - Real.cos (2 * π * x)) ≤ w * ((2 * π * x) ^ 2 / 2) := by
          gcongr; linarith
        have b : w * ((2 * π * x) ^ 2 / 2) ≤ w * ((2 * π * d) ^ 2 / 2) := by
          have := hx.1
          have := hx.2
          have := Real.pi_pos
          gcongr
        have c' : w * ((2 * π * d) ^ 2 / 2) ≤ 8 := by
          have e : w * ((2 * π * d) ^ 2 / 2) = (π ^ 2 / 2) * (w / (1 + w) ^ 2) := by
            rw [hd]; field_simp
          have : w / (1 + w) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
          have p2 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
          rw [e]
          have q : 0 ≤ w / (1 + w) ^ 2 := by positivity
          nlinarith
        linarith
    _ ≤ _ := by
        apply intervalIntegral.integral_mono_interval (by norm_num) d0.le d1
        · exact Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
        · exact cont.intervalIntegrable _ _

/-- The central part is Gaussian. -/
lemma J_upper {w θ δ : ℝ} (hw : 0 < w) (hθ : 0 < θ) (hδ : 0 < δ)
    (hcos : ∀ x : ℝ, |x| ≤ 1 / 2 → |x| ≤ δ →
      θ * (2 * π ^ 2 * x ^ 2) ≤ 1 - Real.cos (2 * π * x)) :
    J w ≤ (Real.sqrt (2 * π * (θ * w)))⁻¹ + Real.exp (-(8 * δ ^ 2 * w)) := by
  have pi0 := Real.pi_pos
  have far : ∀ x : ℝ, |x| ≤ 1 / 2 → 8 * x ^ 2 ≤ 1 - Real.cos (2 * π * x) := by
    intro x hx
    have := Real.cos_le_one_sub_mul_cos_sq (x := 2 * π * x) (by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]; nlinarith)
    have e : 2 / π ^ 2 * (2 * π * x) ^ 2 = 8 * x ^ 2 := by field_simp; ring
    linarith [e]
  rw [J_eq]
  have cont : Continuous fun x : ℝ => Real.exp (-(w * (1 - Real.cos (2 * π * x)))) := by fun_prop
  have hb : 0 < 2 * π ^ 2 * (θ * w) := by positivity
  have g : Integrable fun x : ℝ => Real.exp (-(2 * π ^ 2 * (θ * w)) * x ^ 2) :=
    integrable_exp_neg_mul_sq hb
  have half : (-(1 / 2 : ℝ)) ≤ 1 / 2 := by norm_num
  calc _ ≤ ∫ x in (-(1 / 2 : ℝ))..(1 / 2),
          (Real.exp (-(2 * π ^ 2 * (θ * w)) * x ^ 2) + Real.exp (-(8 * δ ^ 2 * w))) := by
        apply intervalIntegral.integral_mono_on half (cont.intervalIntegrable _ _)
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
        intro x hx
        have hx' : |x| ≤ 1 / 2 := abs_le.2 hx
        by_cases hxd : |x| ≤ δ
        · have := mul_le_mul_of_nonneg_left (hcos x hx' hxd) hw.le
          have : Real.exp (-(w * (1 - Real.cos (2 * π * x)))) ≤
              Real.exp (-(2 * π ^ 2 * (θ * w)) * x ^ 2) := by
            apply Real.exp_le_exp.2; linarith
          linarith [Real.exp_pos (-(8 * δ ^ 2 * w))]
        · push Not at hxd
          have h2 : δ ^ 2 ≤ x ^ 2 := by
            rw [← sq_abs x]; gcongr
          have := mul_le_mul_of_nonneg_left (far x hx') hw.le
          have : Real.exp (-(w * (1 - Real.cos (2 * π * x)))) ≤ Real.exp (-(8 * δ ^ 2 * w)) := by
            apply Real.exp_le_exp.2; nlinarith
          linarith [Real.exp_pos (-(2 * π ^ 2 * (θ * w)) * x ^ 2)]
    _ = (∫ x in (-(1 / 2 : ℝ))..(1 / 2), Real.exp (-(2 * π ^ 2 * (θ * w)) * x ^ 2)) +
          Real.exp (-(8 * δ ^ 2 * w)) := by
        rw [intervalIntegral.integral_add (g.intervalIntegrable) (by simp)]
        congr 1
        rw [intervalIntegral.integral_const]; norm_num
    _ ≤ _ := by
        gcongr
        rw [intervalIntegral.integral_of_le half]
        calc _ ≤ ∫ x : ℝ, Real.exp (-(2 * π ^ 2 * (θ * w)) * x ^ 2) :=
              setIntegral_le_integral g (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
          _ = _ := by
              rw [integral_gaussian, ← Real.sqrt_inv]
              congr 1
              field_simp

end MarginCost
