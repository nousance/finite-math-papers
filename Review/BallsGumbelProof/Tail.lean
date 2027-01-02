module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # The normal tail at the scale of the largest of N values -/

noncomputable section
namespace BallsGumbel
open Filter Topology MeasureTheory ProbabilityTheory

/-- The standard normal tail. -/
def Q (u : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Ioi u)

def phi (x : ℝ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))

lemma phi_pos (x : ℝ) : 0 < phi x := by unfold phi; positivity

lemma phi_pdf : gaussianPDFReal 0 1 = phi := by
  funext x; unfold gaussianPDFReal phi; simp [neg_div]

lemma Q_int (u : ℝ) : Q u = ∫ x in Set.Ioi u, phi x := by
  unfold Q Measure.real
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, phi_pdf,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ => (phi_pos x).le)]

lemma phi_deriv (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  unfold phi
  have h : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert this using 1; simp
  convert (h.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹) using 1; ring

lemma phi_top : Tendsto phi atTop (𝓝 0) := by
  unfold phi
  have h : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (Real.sqrt (2 * Real.pi))⁻¹

lemma anti {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x => -(phi x / x)) (phi x * (1 + 1 / x ^ 2)) x := by
  refine HasDerivAt.congr_deriv (f' := -((-x * phi x * id x - phi x * 1) / id x ^ 2)) ((phi_deriv x).div (hasDerivAt_id x) hx.ne').neg ?_
  change -((-x * phi x * x - phi x * 1) / x ^ 2) = _
  field_simp; ring

lemma mills {u : ℝ} (hu : 0 < u) : Q u ≤ phi u / u ∧ phi u / u ≤ (1 + 1 / u ^ 2) * Q u := by
  have d : ∀ x ∈ Set.Ici u, HasDerivAt (fun x => -(phi x / x)) (phi x * (1 + 1 / x ^ 2)) x := fun x hx => anti (hu.trans_le hx)
  have n : ∀ x ∈ Set.Ioi u, 0 ≤ phi x * (1 + 1 / x ^ 2) := fun x _ => by have := phi_pos x; positivity
  have t : Tendsto (fun x => -(phi x / x)) atTop (𝓝 0) := by
    simpa using (phi_top.div_atTop tendsto_id).neg
  have i := integrableOn_Ioi_deriv_of_nonneg' d n t
  have e := integral_Ioi_of_hasDerivAt_of_nonneg' d n t
  have j : IntegrableOn phi (Set.Ioi u) := by rw [← phi_pdf]; exact (integrable_gaussianPDFReal 0 1).integrableOn
  rw [zero_sub, neg_neg] at e
  rw [Q_int, ← e]
  constructor
  · refine setIntegral_mono_on j i measurableSet_Ioi fun x hx => ?_
    have := phi_pos x
    exact le_mul_of_one_le_right this.le (le_add_of_nonneg_right (by positivity))
  · rw [← integral_const_mul]
    refine setIntegral_mono_on i (j.const_mul _) measurableSet_Ioi fun x hx => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (phi_pos x).le
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hu.le (le_of_lt hx) 2)

/-- The centering b for N values. -/
def scale (N : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log N) - (Real.log (Real.log N) + Real.log (4 * Real.pi)) / (2 * Real.sqrt (2 * Real.log N))

def rad (N : ℝ) : ℝ := Real.sqrt (2 * Real.log N)
def shift (r : ℝ) : ℝ := (2 * Real.log r - Real.log 2 + Real.log (4 * Real.pi)) / (2 * r)

lemma scale_eq {N : ℝ} (hN : 1 < N) : scale N = rad N - shift (rad N) := by
  have L := Real.log_pos hN
  unfold scale shift
  rw [show Real.sqrt (2 * Real.log N) = rad N from rfl]
  congr 3
  unfold rad
  rw [Real.log_sqrt (by positivity), Real.log_mul two_ne_zero L.ne']; ring

lemma shift_top : Tendsto shift atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun r : ℝ => (-Real.log 2 + Real.log (4 * Real.pi)) / (2 * r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  have := h1.add h2
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  unfold shift; field_simp; ring

/-- N exp(-b^2/2) in closed form. -/
lemma scale_exp {N : ℝ} (hN : 1 < N) :
    N * Real.exp (-(scale N ^ 2 / 2)) = Real.sqrt (2 * Real.pi) * rad N * Real.exp (-(shift (rad N) ^ 2 / 2)) := by
  have L := Real.log_pos hN
  have r0 : 0 < rad N := Real.sqrt_pos.2 (by positivity)
  have r2 : rad N ^ 2 = 2 * Real.log N := Real.sq_sqrt (by positivity)
  have k : rad N * shift (rad N) = Real.log (Real.sqrt (2 * Real.pi) * rad N) := by
    rw [Real.log_mul (by positivity) r0.ne', Real.log_sqrt (by positivity)]
    unfold shift
    rw [show (4 * Real.pi) = 2 * (2 * Real.pi) by ring, Real.log_mul two_ne_zero (by positivity)]
    field_simp; ring
  rw [scale_eq hN]
  have e1 : -((rad N - shift (rad N)) ^ 2 / 2) = -Real.log N + rad N * shift (rad N) + -(shift (rad N) ^ 2 / 2) := by
    have : -((rad N - shift (rad N)) ^ 2 / 2) = -(rad N ^ 2) / 2 + rad N * shift (rad N) + -(shift (rad N) ^ 2 / 2) := by ring
    rw [this, r2]; ring
  rw [e1, Real.exp_add, Real.exp_add, k, Real.exp_log (by positivity), Real.exp_neg, Real.exp_log (by linarith)]
  have : N ≠ 0 := by linarith
  field_simp

variable {α : Type} {l : Filter α} {N v : α → ℝ} {x : ℝ}

lemma rad_top (hN : Tendsto N l atTop) : Tendsto (fun a => rad (N a)) l atTop :=
  Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp hN).const_mul_atTop two_pos)

lemma scale_top (hN : Tendsto N l atTop) : Tendsto (fun a => scale (N a)) l atTop := by
  have h := (rad_top hN).atTop_add ((shift_top.comp (rad_top hN)).neg)
  refine h.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 1] with a ha
  rw [scale_eq ha]; simp [Function.comp, sub_eq_add_neg]

lemma close (hN : Tendsto N l atTop) (hv : Tendsto (fun a => scale (N a) * (v a - scale (N a))) l (𝓝 x)) :
    Tendsto (fun a => v a - scale (N a)) l (𝓝 0) := by
  have h := hv.div_atTop (scale_top hN)
  refine h.congr' ?_
  filter_upwards [(scale_top hN).eventually_gt_atTop 0] with a ha
  field_simp

lemma density (hN : Tendsto N l atTop) (hv : Tendsto (fun a => scale (N a) * (v a - scale (N a))) l (𝓝 x)) :
    Tendsto (fun a => N a * Real.exp (-(v a ^ 2 / 2)) / (Real.sqrt (2 * Real.pi) * rad (N a))) l (𝓝 (Real.exp (-x))) := by
  have c := close hN hv
  have h1 : Tendsto (fun a => -(shift (rad (N a)) ^ 2 / 2) + -(scale (N a) * (v a - scale (N a))) + -((v a - scale (N a)) ^ 2 / 2)) l (𝓝 (-x)) := by
    simpa using ((((shift_top.comp (rad_top hN)).pow 2).div_const 2).neg.add hv.neg).add (((c.pow 2).div_const 2).neg)
  refine ((Real.continuous_exp.tendsto _).comp h1).congr' ?_
  filter_upwards [hN.eventually_gt_atTop 1, (rad_top hN).eventually_gt_atTop 0] with a ha hr
  have e : -(v a ^ 2 / 2) = -(scale (N a) ^ 2 / 2) + (-(scale (N a) * (v a - scale (N a))) + -((v a - scale (N a)) ^ 2 / 2)) := by ring
  rw [e, Real.exp_add, ← mul_assoc, scale_exp ha, Function.comp_apply, add_assoc, Real.exp_add]
  have : 0 < Real.sqrt (2 * Real.pi) := by positivity
  field_simp

/-- N Q(b + x/b + o(1/b)) tends to exp(-x). -/
theorem tail_limit (hN : Tendsto N l atTop) (hv : Tendsto (fun a => scale (N a) * (v a - scale (N a))) l (𝓝 x)) :
    Tendsto (fun a => N a * Q (v a)) l (𝓝 (Real.exp (-x))) := by
  have c := close hN hv
  have vt : Tendsto v l atTop := by
    refine ((scale_top hN).atTop_add c).congr fun a => by ring
  have r : Tendsto (fun a => rad (N a) / v a) l (𝓝 1) := by
    have h : Tendsto (fun a => 1 + (shift (rad (N a)) - (v a - scale (N a))) / v a) l (𝓝 1) := by
      simpa using ((((shift_top.comp (rad_top hN)).sub c).div_atTop vt)).const_add 1
    refine h.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 1, vt.eventually_gt_atTop 0] with a ha hv
    rw [scale_eq ha]; field_simp; ring
  have m : Tendsto (fun a => N a * (phi (v a) / v a)) l (𝓝 (Real.exp (-x))) := by
    have := (density hN hv).mul r
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [(rad_top hN).eventually_gt_atTop 0, vt.eventually_gt_atTop 0] with a hr hv
    have : 0 < Real.sqrt (2 * Real.pi) := by positivity
    unfold phi; field_simp
  have w : Tendsto (fun a => (1 + 1 / v a ^ 2)⁻¹) l (𝓝 1) := by
    have : Tendsto (fun a => 1 / v a ^ 2) l (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp vt)
    simpa using (this.const_add 1).inv₀ (by simp)
  have m2 := m.mul w
  rw [mul_one] at m2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' m2 m ?_ ?_
  · filter_upwards [hN.eventually_gt_atTop 0, vt.eventually_gt_atTop 0] with a ha hv
    have p : 0 < 1 + 1 / v a ^ 2 := by positivity
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    rw [← div_eq_mul_inv, div_le_iff₀ p, mul_comm]
    exact (mills hv).2
  · filter_upwards [hN.eventually_gt_atTop 0, vt.eventually_gt_atTop 0] with a ha hv
    exact mul_le_mul_of_nonneg_left (mills hv).1 ha.le

end BallsGumbel
