module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public section

/-!
# Two explicit image laws

On each half of the unit interval the map has a differentiable inverse. The change of
variables gives the image measure there. The two halves give equal densities.
-/

noncomputable section
namespace FiniteMath.WalkMore

open MeasureTheory Set Real

def uniform : Measure ℝ := volume.restrict (Icc 0 1)

def fairFactor (u : ℝ) : ℝ := |cos (π * u)|

def lazyFactor (p u : ℝ) : ℝ := 1 - 4*p*sin (π * u)^2

def fairDensity (x : ℝ) : ℝ := if x ∈ Icc 0 1 then 2 / (π * √(1 - x^2)) else 0

def lazyDensity (p x : ℝ) : ℝ :=
  if x ∈ Icc (1 - 4*p) 1 then 1 / (π * √((1 - x) * (x - (1 - 4*p)))) else 0

/-- The image law on an interval where g has the differentiable inverse h. -/
theorem branch {g h h' d : ℝ → ℝ} {T J : Set ℝ} (hg : Measurable g) (hT : MeasurableSet T)
    (hd : ∀ x ∈ T, HasDerivAt h (h' x) x) (he : ∀ x ∈ T, |h' x| = d x)
    (right : ∀ x ∈ T, h x ∈ J ∧ g (h x) = x) (left : ∀ u ∈ J, g u ∈ T ∧ h (g u) = u) :
    (volume.restrict J).map g =
      (volume.restrict T).withDensity fun x => ENNReal.ofReal (d x) := by
  refine Measure.ext fun S hS => ?_
  have himg : h '' (S ∩ T) = g ⁻¹' S ∩ J := by
    ext u
    constructor
    · rintro ⟨x, ⟨hx, hxT⟩, rfl⟩
      exact ⟨by rw [mem_preimage, (right x hxT).2]; exact hx, (right x hxT).1⟩
    · rintro ⟨hu, huJ⟩
      exact ⟨g u, ⟨hu, (left u huJ).1⟩, (left u huJ).2⟩
  have hinj : InjOn h (S ∩ T) := fun x hx y hy hxy => by
    rw [← (right x hx.2).2, hxy, (right y hy.2).2]
  have hm := hS.inter hT
  have key := lintegral_image_eq_lintegral_abs_deriv_mul hm
    (fun x hx => (hd x hx.2).hasDerivWithinAt) hinj (fun _ => 1)
  rw [Measure.map_apply hg hS, Measure.restrict_apply (hg hS), withDensity_apply _ hS,
    Measure.restrict_restrict hS, ← himg]
  simp only [mul_one, lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ,
    univ_inter] at key
  rw [key]
  exact setLIntegral_congr_fun hm fun x hx => by simp only [he x hx.2]

/-- Split the unit interval at 1/2 and add two equal densities. -/
theorem two_branches {g d : ℝ → ℝ} {T : Set ℝ} (hg : Measurable g) (hd : ∀ x, 0 ≤ d x)
    (hm : Measurable d)
    (h1 : (volume.restrict (Ioo 0 (1/2))).map g =
      (volume.restrict T).withDensity fun x => ENNReal.ofReal (d x))
    (h2 : (volume.restrict (Ioo (1/2) 1)).map g =
      (volume.restrict T).withDensity fun x => ENNReal.ofReal (d x)) :
    uniform.map g = (volume.restrict T).withDensity fun x => ENNReal.ofReal (2 * d x) := by
  have hs : uniform = volume.restrict (Ioo 0 (1/2)) + volume.restrict (Ioo (1/2) 1) := by
    rw [uniform, ← restrict_Ioc_eq_restrict_Icc,
      ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),
      Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc]
  rw [hs, Measure.map_add _ _ hg, h1, h2, ← withDensity_add_left hm.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.add_apply, ← ENNReal.ofReal_add (hd x) (hd x), two_mul]

end FiniteMath.WalkMore
