module

public import Review.ExpansionTermsProof.ReductionDefs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! # Concentration of a weighted sum of independent bounded variables

The proof compares with a Gaussian weight and bounds characteristic functions. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Real

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}

theorem integrable_bounded {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (h : ∀ᵐ ω ∂μ, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf C h

/-- The characteristic function of one bounded variable with variance at least one half. -/
theorem factor {X : Ω → ℝ} (hX : Measurable X) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (-1) 1)
    (hv : 1/2 ≤ Var[X; P]) {s : ℝ} (hs : |s| ≤ 1) :
    ‖charFun (P.map X) s‖ ≤ Real.exp (-(s ^ 2 / π ^ 2)) := by
  have hb' : ∀ᵐ ω ∂P, |X ω| ≤ 1 := hb.mono fun ω h => abs_le.mpr h
  let C := ∫ ω, Real.cos (s * X ω) ∂P
  let S := ∫ ω, Real.sin (s * X ω) ∂P
  have hcos : Integrable (fun ω => Real.cos (s * X ω)) P :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => Real.abs_cos_le_one _)
  have hsin : Integrable (fun ω => Real.sin (s * X ω)) P :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => Real.abs_sin_le_one _)
  have hX1 : Integrable X P := Integrable.of_bound hX.aestronglyMeasurable 1 hb'
  have hX2 : Integrable (fun ω => X ω ^ 2) P := by
    refine Integrable.of_bound (by fun_prop) 1 (hb'.mono fun ω h => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h
  have hφ : charFun (P.map X) s = C + S * Complex.I := by
    rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
    have : ∀ ω, Complex.exp (s * X ω * Complex.I) =
        ((Real.cos (s * X ω) : ℝ) : ℂ) + ((Real.sin (s * X ω) : ℝ) : ℂ) * Complex.I := by
      intro ω
      rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    simp_rw [this]
    rw [integral_add hcos.ofReal (hsin.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal]
  have hn : ‖charFun (P.map X) s‖ ^ 2 = C ^ 2 + S ^ 2 := by
    rw [hφ, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hdouble : C ^ 2 + S ^ 2 = ∫ ω, ∫ ω', Real.cos (s * (X ω - X ω')) ∂P ∂P := by
    have : ∀ ω, ∫ ω', Real.cos (s * (X ω - X ω')) ∂P =
        Real.cos (s * X ω) * C + Real.sin (s * X ω) * S := by
      intro ω
      simp_rw [mul_sub, Real.cos_sub]
      rw [integral_add (hcos.const_mul _) (hsin.const_mul _), integral_const_mul, integral_const_mul]
    simp_rw [this]
    rw [integral_add (hcos.mul_const _) (hsin.mul_const _), integral_mul_const, integral_mul_const]
    ring
  let E := ∫ ω, X ω ∂P
  let E2 := ∫ ω, X ω ^ 2 ∂P
  have hvar : Var[X; P] = E2 - E ^ 2 := by
    have hm : MemLp X 2 P := MemLp.of_bound hX.aestronglyMeasurable 1 hb'
    exact variance_eq_sub hm
  have hquad (a b c : ℝ) : Integrable (fun ω => a + b * X ω + c * X ω ^ 2) P ∧
      ∫ ω, (a + b * X ω + c * X ω ^ 2) ∂P = a + b * E + c * E2 := by
    have i1 : Integrable (fun ω => a + b * X ω) P := (integrable_const a).add (hX1.const_mul b)
    have i2 : Integrable (fun ω => c * X ω ^ 2) P := hX2.const_mul c
    refine ⟨i1.add i2, ?_⟩
    rw [integral_add i1 i2, integral_add (integrable_const a) (hX1.const_mul b),
      integral_const_mul, integral_const_mul]
    simp [E, E2]
  have hin : ∀ᵐ ω ∂P, ∫ ω', Real.cos (s * (X ω - X ω')) ∂P ≤
      1 - 2 / π ^ 2 * s ^ 2 * (X ω ^ 2 - 2 * X ω * E + E2) := by
    filter_upwards [hb] with ω hω
    let q := 2 / π ^ 2 * s ^ 2
    obtain ⟨i1, h1⟩ := hquad (1 - q * X ω ^ 2) (2 * q * X ω) (-q)
    rw [show 1 - 2 / π ^ 2 * s ^ 2 * (X ω ^ 2 - 2 * X ω * E + E2) =
      1 - q * X ω ^ 2 + 2 * q * X ω * E + -q * E2 by simp only [q]; ring, ← h1]
    refine integral_mono_ae ?_ i1 ?_
    · exact Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => Real.abs_cos_le_one _)
    · filter_upwards [hb] with ω' hω'
      have h2 : |s * (X ω - X ω')| ≤ π := by
        rw [abs_mul]
        have : |X ω - X ω'| ≤ 2 := abs_le.mpr ⟨by linarith [hω.1, hω'.2], by linarith [hω.2, hω'.1]⟩
        calc |s| * |X ω - X ω'| ≤ 1 * 2 := mul_le_mul hs this (abs_nonneg _) zero_le_one
          _ ≤ π := by linarith [Real.two_le_pi]
      refine (Real.cos_le_one_sub_mul_cos_sq h2).trans_eq ?_
      simp only [q]
      ring
  have hout : C ^ 2 + S ^ 2 ≤ 1 - 2 / π ^ 2 * s ^ 2 * (2 * Var[X; P]) := by
    rw [hdouble]
    let q := 2 / π ^ 2 * s ^ 2
    obtain ⟨i1, h1⟩ := hquad (1 - q * E2) (2 * q * E) (-q)
    rw [show 1 - 2 / π ^ 2 * s ^ 2 * (2 * Var[X; P]) = 1 - q * E2 + 2 * q * E * E + -q * E2 by
      simp only [q, hvar]; ring, ← h1]
    refine integral_mono_ae ?_ i1 (hin.mono fun ω h => h.trans_eq ?_)
    · have : (fun ω => ∫ ω', Real.cos (s * (X ω - X ω')) ∂P) =
          fun ω => Real.cos (s * X ω) * C + Real.sin (s * X ω) * S := by
        funext ω
        simp_rw [mul_sub, Real.cos_sub]
        rw [integral_add (hcos.const_mul _) (hsin.const_mul _), integral_const_mul,
          integral_const_mul]
      rw [this]
      exact (hcos.mul_const _).add (hsin.mul_const _)
    · simp only [q]
      ring
  have hfin : ‖charFun (P.map X) s‖ ^ 2 ≤ Real.exp (-(s ^ 2 / π ^ 2)) ^ 2 := by
    rw [hn, ← Real.exp_natCast_mul]
    refine hout.trans ?_
    have h1 : 2 / π ^ 2 * s ^ 2 * 1 ≤ 2 / π ^ 2 * s ^ 2 * (2 * Var[X; P]) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 := Real.add_one_le_exp (((2 : ℕ) : ℝ) * -(s ^ 2 / π ^ 2))
    have h3 : ((2 : ℕ) : ℝ) * -(s ^ 2 / π ^ 2) = -(2 / π ^ 2 * s ^ 2 * 1) := by
      push_cast
      ring
    rw [h3] at h2 ⊢
    linarith
  exact le_of_sq_le_sq hfin (Real.exp_pos _).le

/-- A Gaussian weight bounds the probability of an interval by the characteristic function. -/
theorem interval_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (z : ℝ) {h : ℝ} (hh : 0 < h) :
    ν.real {x | |x - z| ≤ h} ≤
      Real.exp (1/2) * ∫ t, ‖charFun ν t‖ ∂(gaussianReal 0 (Real.toNNReal (h⁻¹ ^ 2))) := by
  let v := Real.toNNReal (h⁻¹ ^ 2)
  have hv : (v : ℝ) = h⁻¹ ^ 2 := Real.coe_toNNReal _ (by positivity)
  let g : ℝ → ℝ := fun x => Real.exp (-(h⁻¹ ^ 2 * (x - z) ^ 2 / 2))
  have hg0 (x) : 0 ≤ g x := (Real.exp_pos _).le
  have hg1 (x) : g x ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ h⁻¹ ^ 2 * (x - z) ^ 2 / 2 := by positivity
    linarith)
  have hgi : Integrable g ν := Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
    exact hg1 x)
  have h1 : ν.real {x | |x - z| ≤ h} ≤ Real.exp (1/2) * ∫ x, g x ∂ν := by
    have hm : MeasurableSet {x : ℝ | |x - z| ≤ h} := measurableSet_le (by fun_prop) (by fun_prop)
    rw [← integral_indicator_one hm, ← integral_const_mul]
    refine integral_mono ((integrable_const 1).indicator hm) (hgi.const_mul _) fun x => ?_
    change Set.indicator _ _ x ≤ Real.exp (1/2) * g x
    by_cases hx : |x - z| ≤ h
    · rw [Set.indicator_of_mem (by exact hx), Pi.one_apply, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have h2 : (x - z) ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hx).1]) (abs_le.mp hx).2
      have h3 : h⁻¹ ^ 2 * (x - z) ^ 2 ≤ 1 := by
        rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
        exact h2
      linarith
    · rw [Set.indicator_of_notMem (by exact hx)]
      exact mul_nonneg (Real.exp_pos _).le (hg0 x)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  let F : ℝ → ℝ → ℂ := fun x t => Complex.exp (t * (x - z) * Complex.I)
  have hF (x t : ℝ) : ‖F x t‖ = 1 := by
    simp only [F]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
    exact Complex.norm_exp_ofReal_mul_I _
  have hFi : Integrable (Function.uncurry F) (ν.prod (gaussianReal 0 v)) := by
    refine Integrable.of_bound (by unfold F; fun_prop) 1 (Eventually.of_forall fun p => ?_)
    exact (hF p.1 p.2).le
  have h2 : ((∫ x, g x ∂ν : ℝ) : ℂ) = ∫ t, Complex.exp (-(t * z * Complex.I)) * charFun ν t
      ∂(gaussianReal 0 v) := by
    rw [← integral_complex_ofReal]
    have h3 (x : ℝ) : ((g x : ℝ) : ℂ) = ∫ t, F x t ∂(gaussianReal 0 v) := by
      have h4 := charFun_gaussianReal (μ := 0) (v := v) (x - z)
      rw [charFun_apply_real] at h4
      have h5 : ∀ t : ℝ, F x t = Complex.exp (((x - z : ℝ) : ℂ) * t * Complex.I) := fun t => by
        simp only [F]
        push_cast
        ring_nf
      simp_rw [h5]
      rw [h4]
      simp only [g]
      push_cast
      congr 1
      rw [show ((v : ℝ≥0) : ℂ) = ((v : ℝ) : ℂ) from rfl, hv]
      push_cast
      ring
    simp_rw [h3]
    rw [integral_integral_swap hFi]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change ∫ x, F x t ∂ν = Complex.exp _ * charFun ν t
    rw [charFun_apply_real, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change Complex.exp _ = Complex.exp _ * Complex.exp _
    rw [← Complex.exp_add]
    congr 1
    ring
  have h3 : ∫ x, g x ∂ν = ‖((∫ x, g x ∂ν : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hg0)]
  rw [h3, h2]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change ‖Complex.exp _ * _‖ = _
  rw [norm_mul, show -((t : ℂ) * z * Complex.I) = ((-(t * z) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The Gaussian average of a function which decays near zero. -/
theorem gaussian_average {φ : ℝ → ℝ} (hφ : Measurable φ) (h0 : ∀ t, 0 ≤ φ t) (h1 : ∀ t, φ t ≤ 1)
    {a τ : ℝ} {v : ℝ≥0} (ha : 0 < a) (hτ : 0 < τ) (hv : v ≠ 0)
    (h : ∀ t, |t| ≤ τ → φ t ≤ Real.exp (-a * t ^ 2)) :
    ∫ t, φ t ∂(gaussianReal 0 v) ≤ (√(2 * π * v))⁻¹ * √(π / a) + v / τ ^ 2 := by
  let S : Set ℝ := {t | τ ≤ |t|}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
  have he : Integrable (fun t : ℝ => Real.exp (-a * t ^ 2)) (gaussianReal 0 v) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
  have hs : Integrable (S.indicator (1 : ℝ → ℝ)) (gaussianReal 0 v) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hi : Integrable φ (gaussianReal 0 v) :=
    Integrable.of_bound hφ.aestronglyMeasurable 1 (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 t)]
      exact h1 t)
  have hle : ∫ t, φ t ∂(gaussianReal 0 v) ≤
      ∫ t, Real.exp (-a * t ^ 2) ∂(gaussianReal 0 v) + (gaussianReal 0 v).real S := by
    rw [← integral_indicator_one hS, ← integral_add he hs]
    refine integral_mono hi (he.add hs) fun t => ?_
    change φ t ≤ Real.exp (-a * t ^ 2) + S.indicator 1 t
    by_cases ht : τ ≤ |t|
    · rw [Set.indicator_of_mem (by exact ht), Pi.one_apply]
      linarith [h1 t, Real.exp_pos (-a * t ^ 2)]
    · rw [Set.indicator_of_notMem (by exact ht), add_zero]
      exact h t (not_le.mp ht).le
  refine hle.trans (add_le_add ?_ ?_)
  · rw [integral_gaussianReal_eq_integral_smul hv, ← integral_gaussian a, ← integral_const_mul]
    have hd : Integrable (fun t : ℝ => Real.exp (-a * t ^ 2)) := integrable_exp_neg_mul_sq ha
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => ?_) (hd.const_mul _)
      (Eventually.of_forall fun t => ?_)
    · exact smul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le
    · change gaussianPDFReal 0 v t • Real.exp (-a * t ^ 2) ≤ _
      rw [smul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [gaussianPDFReal]
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
      have : 0 ≤ (t - 0) ^ 2 / (2 * v) := by positivity
      rw [neg_div]
      linarith
  · have hm : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
    have h2 := meas_ge_le_variance_div_sq hm hτ
    rw [variance_id_gaussianReal] at h2
    have h3 : (gaussianReal 0 v)[id] = 0 := integral_id_gaussianReal
    rw [h3] at h2
    simp only [id, sub_zero] at h2
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2

/-- Lemma 2. The constant depends on the probability alone. -/
theorem scalar {b : ℝ} (hb : 0 < b) : ∃ D, Scalar b D := by
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ Real.exp (1/2) / K ^ 2 ≤ b / 2 := by
    let e := Real.exp (1/2)
    have he : 0 < e := Real.exp_pos _
    refine ⟨max 1 (2 * e / b), le_max_left _ _, ?_⟩
    have h1 : 1 ≤ max 1 (2 * e / b) := le_max_left _ _
    have h2 : 2 * e / b ≤ max 1 (2 * e / b) := le_max_right _ _
    rw [div_le_iff₀ (by positivity)]
    have h3 : 2 * e / b ≤ max 1 (2 * e / b) ^ 2 := by nlinarith
    rw [div_le_iff₀ hb] at h3
    change e ≤ _
    nlinarith
  let A := Real.exp (1/2) * (K * π)
  have hA : 0 < A := by positivity
  refine ⟨max 1 (2 * A / b), le_max_left _ _, ?_⟩
  intro Ω _ P _ N X hX hind hbd hvar u z r hr hp
  by_cases hu : u = 0
  · subst hu
    have h1 : norm₂ (0 : Fin N → ℝ) = 0 := by simp [norm₂]
    rw [h1]
    positivity
  let M := max r ‖u‖
  have hM : 0 < M := hr.trans_le (le_max_left _ _)
  have hn : 0 < norm₂ u := by
    refine Real.sqrt_pos.mpr ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ _, by
      have : u i ≠ 0 := hi
      positivity⟩
  have hns : norm₂ u ^ 2 = ∑ i, u i ^ 2 := Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)
  let S : Ω → ℝ := fun ω => ∑ i, u i * X i ω
  have hS : Measurable S := by fun_prop
  let ν := P.map S
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map_iff hS.aemeasurable |>.mpr inferInstance
  have hφ (t : ℝ) (ht : |t| ≤ M⁻¹) : ‖charFun ν t‖ ≤ Real.exp (-(norm₂ u ^ 2 / π ^ 2) * t ^ 2) := by
    have h1 : charFun ν = ∏ i, charFun (P.map fun ω => u i * X i ω) := by
      have h2 : iIndepFun (fun i ω => u i * X i ω) P :=
        hind.comp (fun i x => u i * x) fun i => by fun_prop
      exact h2.charFun_map_fun_sum_eq_prod fun i => ((hX i).const_mul _).aemeasurable
    rw [h1, Finset.prod_apply, norm_prod]
    have h3 (i : Fin N) : ‖charFun (P.map fun ω => u i * X i ω) t‖ ≤
        Real.exp (-((u i * t) ^ 2 / π ^ 2)) := by
      rw [charFun_map_mul_comp (hX i).aemeasurable]
      refine factor (hX i) (hbd i) (hvar i) ?_
      rw [abs_mul]
      have h4 : |u i| ≤ M := (norm_le_pi_norm u i).trans (le_max_right _ _)
      calc |u i| * |t| ≤ M * M⁻¹ := mul_le_mul h4 ht (abs_nonneg _) hM.le
        _ = 1 := mul_inv_cancel₀ hM.ne'
    refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h3 i).trans_eq ?_
    rw [← Real.exp_sum, hns]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_mul, sum_div, sum_div, sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  let h := K * M
  have hh : 0 < h := by positivity
  have hsub : b < ν.real {x | |x - z| ≤ h} := by
    refine hp.trans_le ?_
    have h1 : ν.real {x | |x - z| ≤ h} = P.real (S ⁻¹' {x | |x - z| ≤ h}) :=
      map_measureReal_apply hS (measurableSet_le (by fun_prop) (by fun_prop))
    rw [h1]
    refine measureReal_mono fun ω hω => ?_
    have h2 : |S ω - z| ≤ r := hω
    refine h2.trans ((le_max_left r ‖u‖).trans ?_)
    exact le_mul_of_one_le_left hM.le hK0
  have hv : Real.toNNReal (h⁻¹ ^ 2) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    positivity
  have h1 := interval_le ν z hh
  have h2 := gaussian_average (φ := fun t => ‖charFun ν t‖) measurable_charFun.norm
    (fun t => norm_nonneg _) (fun t => norm_charFun_le_one t)
    (by positivity : 0 < norm₂ u ^ 2 / π ^ 2) (inv_pos.mpr hM) hv hφ
  have h3 : ((Real.toNNReal (h⁻¹ ^ 2) : ℝ≥0) : ℝ) = h⁻¹ ^ 2 := Real.coe_toNNReal _ (by positivity)
  rw [h3] at h2
  have h4 : h⁻¹ ^ 2 / M⁻¹ ^ 2 = 1 / K ^ 2 := by
    simp only [h]
    field_simp
  have h5 : (√(2 * π * h⁻¹ ^ 2))⁻¹ * √(π / (norm₂ u ^ 2 / π ^ 2)) ≤ K * π * M / norm₂ u := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h6 : (2 * π * h⁻¹ ^ 2)⁻¹ * (π / (norm₂ u ^ 2 / π ^ 2)) = (K * π * M / norm₂ u) ^ 2 / 2 := by
      simp only [h]
      field_simp
    rw [h6]
    have : 0 ≤ (K * π * M / norm₂ u) ^ 2 := by positivity
    linarith
  rw [h4] at h2
  have h6 : b < A * M / norm₂ u + b / 2 := by
    refine hsub.trans_le (h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left h5 _))
      (Real.exp_pos _).le).trans ?_))
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) ?_
    · simp only [A]
      ring
    · rw [mul_one_div]
      exact hK
  have h7 : b / 2 < A * M / norm₂ u := by linarith
  rw [lt_div_iff₀ hn] at h7
  have h8 : norm₂ u ≤ 2 * A / b * M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith
  exact h8.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM.le)

end FiniteMath.Verification.ExpansionTermsReduction
end
