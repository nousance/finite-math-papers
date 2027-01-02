module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-!
# Integration by parts on a torus

Each integer vector c gives an angle on the n-torus. We record the square of the
sine of that angle as tt and the product of its sine and cosine as yy. Translation
invariance makes the integral of a directional derivative vanish.
-/

noncomputable section
namespace LazyWalk.Range

open MeasureTheory Finset
open scoped Classical Real

abbrev T (n : ℕ) := Fin n → UnitAddCircle

variable {n : ℕ}

def ang (c : Fin n → ℤ) (θ : T n) : UnitAddCircle := ∑ l, c l • θ l

/-- The square of the sine at the angle named by c. -/
def tt (c : Fin n → ℤ) (θ : T n) : ℝ := (1 - (AddCircle.toCircle (ang c θ) : ℂ).re) / 2

/-- Sine times cosine at the same angle. -/
def yy (c : Fin n → ℤ) (θ : T n) : ℝ := (AddCircle.toCircle (ang c θ) : ℂ).im / 2

def pair (c : Fin n → ℤ) (u : Fin n → ℝ) : ℝ := ∑ l, (c l : ℝ) * u l

/-- Translation by z along the real direction u. -/
def sh (u : Fin n → ℝ) (z : ℝ) : T n := fun l => ((z * u l / π : ℝ) : UnitAddCircle)

lemma continuous_ang (c : Fin n → ℤ) : Continuous (ang c) := by
  unfold ang; fun_prop

lemma continuous_circ (c : Fin n → ℤ) :
    Continuous fun θ : T n => (AddCircle.toCircle (ang c θ) : ℂ) :=
  continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp (continuous_ang c))

@[fun_prop] lemma continuous_tt (c : Fin n → ℤ) : Continuous (tt c) := by
  have h := Complex.continuous_re.comp (continuous_circ c)
  exact (continuous_const.sub h).div_const 2

@[fun_prop] lemma continuous_yy (c : Fin n → ℤ) : Continuous (yy c) :=
  (Complex.continuous_im.comp (continuous_circ c)).div_const 2

lemma circ_sq (c : Fin n → ℤ) (θ : T n) :
    (AddCircle.toCircle (ang c θ) : ℂ).re ^ 2 + (AddCircle.toCircle (ang c θ) : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe (AddCircle.toCircle (ang c θ))
  rw [Complex.normSq_apply] at h
  linarith [h]

lemma yy_sq (c : Fin n → ℤ) (θ : T n) : yy c θ ^ 2 = tt c θ * (1 - tt c θ) := by
  have h := circ_sq c θ
  unfold yy tt
  linarith

lemma tt_nonneg (c : Fin n → ℤ) (θ : T n) : 0 ≤ tt c θ := by
  have h := circ_sq c θ
  unfold tt
  nlinarith [sq_nonneg (AddCircle.toCircle (ang c θ) : ℂ).im]

lemma tt_le_one (c : Fin n → ℤ) (θ : T n) : tt c θ ≤ 1 := by
  have h := circ_sq c θ
  unfold tt
  nlinarith [sq_nonneg (AddCircle.toCircle (ang c θ) : ℂ).im]

lemma sh_add (u : Fin n → ℝ) (z w : ℝ) : sh u (z + w) = sh u z + sh u w := by
  funext l
  simp only [sh, Pi.add_apply, ← AddCircle.coe_add]
  congr 1
  ring

lemma sh_zero (u : Fin n → ℝ) : sh u 0 = 0 := by
  funext l
  simp [sh]

lemma ang_add (c : Fin n → ℤ) (θ φ : T n) : ang c (θ + φ) = ang c θ + ang c φ := by
  simp only [ang, Pi.add_apply, smul_add, sum_add_distrib]

lemma ang_sh (c : Fin n → ℤ) (u : Fin n → ℝ) (z : ℝ) :
    ang c (sh u z) = ((z * pair c u / π : ℝ) : UnitAddCircle) := by
  have h (s : Finset (Fin n)) :
      ∑ l ∈ s, c l • ((z * u l / π : ℝ) : UnitAddCircle) =
        ((∑ l ∈ s, z * ((c l : ℝ) * u l) / π : ℝ) : UnitAddCircle) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert l s hl ih =>
      have he : (c l : ℝ) * (z * u l / π) = z * ((c l : ℝ) * u l) / π := by ring
      rw [sum_insert hl, sum_insert hl, ih, AddCircle.coe_add, ← AddCircle.coe_zsmul,
        zsmul_eq_mul, he]
  have h' := h univ
  rw [← sum_div, ← mul_sum] at h'
  exact h'

lemma circ_sh (c : Fin n → ℤ) (θ : T n) (u : Fin n → ℝ) (z : ℝ) :
    (AddCircle.toCircle (ang c (θ + sh u z)) : ℂ) =
      (AddCircle.toCircle (ang c θ) : ℂ) *
        (Real.cos (2 * pair c u * z) + Real.sin (2 * pair c u * z) * Complex.I) := by
  rw [ang_add, AddCircle.toCircle_add, Circle.coe_mul, ang_sh, AddCircle.toCircle_apply_mk,
    Circle.coe_exp, Complex.exp_mul_I]
  have he : 2 * π / 1 * (z * pair c u / π) = 2 * pair c u * z := by
    field_simp
  rw [he, Complex.ofReal_cos, Complex.ofReal_sin]

lemma tt_sh (c : Fin n → ℤ) (θ : T n) (u : Fin n → ℝ) (z : ℝ) :
    tt c (θ + sh u z) = (1 - ((1 - 2 * tt c θ) * Real.cos (2 * pair c u * z) -
      2 * yy c θ * Real.sin (2 * pair c u * z))) / 2 := by
  unfold tt yy
  rw [circ_sh]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

lemma yy_sh (c : Fin n → ℤ) (θ : T n) (u : Fin n → ℝ) (z : ℝ) :
    yy c (θ + sh u z) = ((1 - 2 * tt c θ) * Real.sin (2 * pair c u * z) +
      2 * yy c θ * Real.cos (2 * pair c u * z)) / 2 := by
  unfold tt yy
  rw [circ_sh]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma linear_deriv (d : ℝ) : HasDerivAt (fun z : ℝ => 2 * d * z) (2 * d) 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * d)

lemma tt_deriv (c : Fin n → ℤ) (θ : T n) (u : Fin n → ℝ) :
    HasDerivAt (fun z => tt c (θ + sh u z)) (2 * pair c u * yy c θ) 0 := by
  simp only [tt_sh]
  have hc := (linear_deriv (pair c u)).cos
  have hs := (linear_deriv (pair c u)).sin
  have h := (((hc.const_mul (1 - 2 * tt c θ)).sub (hs.const_mul (2 * yy c θ))).const_sub 1).div_const 2
  refine h.congr_deriv ?_
  simp
  ring

lemma yy_deriv (c : Fin n → ℤ) (θ : T n) (u : Fin n → ℝ) :
    HasDerivAt (fun z => yy c (θ + sh u z)) (pair c u * (1 - 2 * tt c θ)) 0 := by
  simp only [yy_sh]
  have hc := (linear_deriv (pair c u)).cos
  have hs := (linear_deriv (pair c u)).sin
  have h := ((hs.const_mul (1 - 2 * tt c θ)).add (hc.const_mul (2 * yy c θ))).div_const 2
  refine h.congr_deriv ?_
  simp
  ring

lemma integrable_cont {f : T n → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

instance circle_probability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

lemma integral_constant (r : ℝ) : ∫ _θ : T n, r = r := by
  rw [integral_const, probReal_univ, one_smul]

lemma integral_le {f g : T n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ, f θ ≤ g θ) : ∫ θ, f θ ≤ ∫ θ, g θ :=
  integral_mono (integrable_cont hf) (integrable_cont hg) h

lemma integral_plus {f g : T n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ θ, (f θ + g θ) = (∫ θ, f θ) + ∫ θ, g θ :=
  integral_add (integrable_cont hf) (integrable_cont hg)

lemma integral_minus {f g : T n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ θ, (f θ - g θ) = (∫ θ, f θ) - ∫ θ, g θ :=
  integral_sub (integrable_cont hf) (integrable_cont hg)

lemma exists_bound {f : T n → ℝ} (hf : Continuous f) : ∃ C, ∀ θ, ‖f θ‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun θ => hC θ (Set.mem_univ θ)⟩

/-- The integral of the derivative of a function along a fixed real direction is zero. -/
theorem ibp {G G' : T n → ℝ} (hG : Continuous G) (hG' : Continuous G') (u : Fin n → ℝ)
    (h : ∀ θ, HasDerivAt (fun z => G (θ + sh u z)) (G' θ) 0) : ∫ θ, G' θ = 0 := by
  have hz (θ : T n) (z₀ : ℝ) :
      HasDerivAt (fun z => G (θ + sh u z)) (G' (θ + sh u z₀)) z₀ := by
    have h₁ := h (θ + sh u z₀)
    have h₂ : HasDerivAt (fun z : ℝ => z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
    have h₃ := HasDerivAt.comp z₀ (h₂ := fun z => G (θ + sh u z₀ + sh u z))
      (h := fun z : ℝ => z - z₀) (by simpa using h₁) h₂
    have he : ((fun z => G (θ + sh u z₀ + sh u z)) ∘ fun z : ℝ => z - z₀) =
        fun z => G (θ + sh u z) := by
      funext z
      simp only [Function.comp_apply, add_assoc, ← sh_add]
      congr 3
      ring
    rw [he, mul_one] at h₃
    exact h₃
  obtain ⟨C, hC⟩ := exists_bound hG'
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (T n)))
    (F := fun z θ => G (θ + sh u z)) (F' := fun z θ => G' (θ + sh u z)) (x₀ := (0 : ℝ))
    (s := Set.univ) (bound := fun _ => C) Filter.univ_mem
    (Filter.Eventually.of_forall fun z =>
      (hG.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (integrable_cont (hG.comp (continuous_id.add continuous_const)))
    (hG'.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ z _ => hC _) (integrable_const C)
    (Filter.Eventually.of_forall fun θ z _ => hz θ z)).2
  have hconst : (fun z : ℝ => ∫ θ, G (θ + sh u z)) = fun _ => ∫ θ, G θ := by
    funext z
    exact integral_add_right_eq_self G (sh u z)
  rw [hconst] at hd
  have he := hd.unique (hasDerivAt_const (0 : ℝ) _)
  simpa [sh_zero] using he

/-- Differentiate under the integral when the derivative is bounded near the point. -/
theorem paramDeriv {W W' : ℝ → T n → ℝ} {a₀ : ℝ} {s : Set ℝ} (hs : IsCompact s)
    (hs₀ : s ∈ nhds a₀) (hW : ∀ a, Continuous (W a))
    (hW' : ContinuousOn (fun z : ℝ × T n => W' z.1 z.2) (s ×ˢ Set.univ))
    (hd : ∀ θ, ∀ a ∈ s, HasDerivAt (fun a => W a θ) (W' a θ) a) :
    HasDerivAt (fun a => ∫ θ, W a θ) (∫ θ, W' a₀ θ) a₀ := by
  obtain ⟨C, hC⟩ := (hs.prod isCompact_univ).exists_bound_of_continuousOn hW'
  have hc : Continuous (W' a₀) := by
    have h := hW'.comp (f := fun θ : T n => (a₀, θ)) (s := Set.univ)
      (by fun_prop) (fun θ _ => ⟨mem_of_mem_nhds hs₀, Set.mem_univ θ⟩)
    exact continuousOn_univ.mp h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (T n)))
    (F := W) (F' := W') (x₀ := a₀) (s := s) (bound := fun _ => C) hs₀
    (Filter.Eventually.of_forall fun a => (hW a).aestronglyMeasurable)
    (integrable_cont (hW a₀)) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ a ha => hC (a, θ) ⟨ha, Set.mem_univ θ⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun θ a ha => hd θ a ha)).2

end LazyWalk.Range
