module

public import Review.WalkMoreProof.Law
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The laws of |cos(πU)| and 1 − 4p sin²(πU)
-/

noncomputable section
namespace FiniteMath.WalkMore

open MeasureTheory Set Real

theorem supported {e f : ℝ → ℝ} {a b : ℝ} (h : ∀ x, f x = if x ∈ Icc a b then e x else 0) :
    (volume.restrict (Ioo a b)).withDensity (fun x => ENNReal.ofReal (e x)) =
      volume.withDensity fun x => ENNReal.ofReal (f x) := by
  rw [restrict_Ioo_eq_restrict_Icc, ← withDensity_indicator measurableSet_Icc]
  congr 1
  funext x
  rw [h x]
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx, ite_eq_left hx]
  · rw [indicator_of_notMem hx, ite_eq_right hx, ENNReal.ofReal_zero]

theorem fairFactor_measurable : Measurable fairFactor := by unfold fairFactor; fun_prop

theorem lazyFactor_measurable (p : ℝ) : Measurable (lazyFactor p) := by
  unfold lazyFactor; fun_prop

theorem fair_law :
    uniform.map fairFactor = volume.withDensity fun x => ENNReal.ofReal (fairDensity x) := by
  have hpi := pi_pos
  have deriv (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun x => arccos x / π) (-(1 / √(1 - x^2)) / π) x :=
    (hasDerivAt_arccos (by linarith [hx.1]) (by linarith [hx.2])).div_const π
  have size (x : ℝ) : |-(1 / √(1 - x^2)) / π| = 1 / (π * √(1 - x^2)) := by
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / √(1 - x^2)), abs_of_pos hpi,
      div_div, mul_comm]
  have range (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : arccos x / π ∈ Ioo (0:ℝ) (1/2) := by
    constructor
    · exact div_pos (arccos_pos.mpr hx.2) hpi
    · rw [div_lt_iff₀ hpi]
      linarith [arccos_lt_pi_div_two.mpr hx.1]
  have inverse (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : cos (π * (arccos x / π)) = x := by
    rw [mul_div_cancel₀ _ hpi.ne', cos_arccos (by linarith [hx.1]) hx.2.le]
  have first (u : ℝ) (hu : u ∈ Ioo (0:ℝ) (1/2)) :
      cos (π * u) ∈ Ioo (0:ℝ) 1 ∧ arccos (cos (π * u)) / π = u := by
    have h0 : 0 < π * u := mul_pos hpi hu.1
    have h1 : π * u < π / 2 := by nlinarith [hu.2]
    refine ⟨⟨cos_pos_of_mem_Ioo ⟨by linarith, h1⟩, ?_⟩, ?_⟩
    · rw [← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
    · rw [arccos_cos h0.le (by linarith), mul_div_cancel_left₀ _ hpi.ne']
  have h1 : (volume.restrict (Ioo 0 (1/2))).map fairFactor =
      (volume.restrict (Ioo 0 1)).withDensity fun x => ENNReal.ofReal (1 / (π * √(1 - x^2))) := by
    refine branch fairFactor_measurable measurableSet_Ioo deriv (fun x _ => size x)
      (fun x hx => ⟨range x hx, ?_⟩) fun u hu => ?_
    · rw [fairFactor, inverse x hx, abs_of_pos hx.1]
    · rw [fairFactor, abs_of_pos (first u hu).1.1]
      exact first u hu
  have h2 : (volume.restrict (Ioo (1/2) 1)).map fairFactor =
      (volume.restrict (Ioo 0 1)).withDensity fun x => ENNReal.ofReal (1 / (π * √(1 - x^2))) := by
    have flip (u : ℝ) : cos (π * (1 - u)) = -cos (π * u) := by
      rw [mul_sub, mul_one, cos_pi_sub]
    refine branch (h := fun x => 1 - arccos x / π) fairFactor_measurable measurableSet_Ioo
      (fun x hx => (deriv x hx).const_sub 1) (fun x _ => by rw [abs_neg, size x])
      (fun x hx => ⟨?_, ?_⟩) fun u hu => ?_
    · have := range x hx
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · rw [fairFactor, flip, abs_neg, inverse x hx, abs_of_pos hx.1]
    · have h := first (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have he : fairFactor u = cos (π * (1 - u)) := by
        rw [fairFactor, ← abs_neg, ← flip, abs_of_pos h.1.1]
      rw [he]
      exact ⟨h.1, by rw [h.2]; ring⟩
  rw [two_branches fairFactor_measurable (fun x => by positivity) (by fun_prop) h1 h2]
  refine supported fun x => ?_
  rw [fairDensity]
  congr 1
  ring

theorem lazyFactor_eq (p u : ℝ) : lazyFactor p u = 1 - 2*p + 2*p*cos (2*π*u) := by
  have h := cos_two_mul (π * u)
  rw [cos_sq', ← mul_assoc] at h
  rw [lazyFactor, h]
  ring

theorem lazy_law {p : ℝ} (hp : 0 < p) :
    uniform.map (lazyFactor p) =
      volume.withDensity fun x => ENNReal.ofReal (lazyDensity p x) := by
  have hpi := pi_pos
  let c : ℝ → ℝ := fun x => (x - (1 - 2*p)) / (2*p)
  have inside (x : ℝ) (hx : x ∈ Ioo (1 - 4*p) 1) : -1 < c x ∧ c x < 1 := by
    constructor
    · rw [lt_div_iff₀ (by positivity)]; linarith [hx.1]
    · rw [div_lt_iff₀ (by positivity)]; linarith [hx.2]
  have root (x : ℝ) : √((1 - x) * (x - (1 - 4*p))) = √(1 - c x^2) * (2*p) := by
    have h : (1 - x) * (x - (1 - 4*p)) = (1 - c x^2) * (2*p)^2 := by
      simp only [c]
      field_simp
      ring
    rw [h, sqrt_mul' _ (sq_nonneg _), sqrt_sq (by positivity)]
  have deriv (x : ℝ) (hx : x ∈ Ioo (1 - 4*p) 1) :
      HasDerivAt (fun x => arccos (c x) / (2*π))
        (-(1 / √(1 - c x^2)) * (1 / (2*p)) / (2*π)) x := by
    have hc : HasDerivAt c (1 / (2*p)) x := ((hasDerivAt_id x).sub_const _).div_const _
    exact ((hasDerivAt_arccos (inside x hx).1.ne' (inside x hx).2.ne).comp x hc).div_const _
  have size (x : ℝ) : |-(1 / √(1 - c x^2)) * (1 / (2*p)) / (2*π)| =
      1 / (2 * (π * √((1 - x) * (x - (1 - 4*p))))) := by
    rw [root, abs_div, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / √(1 - c x^2)),
      abs_of_pos (by positivity : 0 < 1 / (2*p)), abs_of_pos (by positivity : 0 < 2*π),
      div_mul_div_comm, div_div]
    ring_nf
  have range (x : ℝ) (hx : x ∈ Ioo (1 - 4*p) 1) : arccos (c x) / (2*π) ∈ Ioo (0:ℝ) (1/2) := by
    constructor
    · exact div_pos (arccos_pos.mpr (inside x hx).2) (by positivity)
    · rw [div_lt_iff₀ (by positivity)]
      have h := arccos_lt_arccos le_rfl (inside x hx).1 (inside x hx).2.le
      rw [arccos_neg_one] at h
      linarith
  have inverse (x : ℝ) (hx : x ∈ Ioo (1 - 4*p) 1) :
      1 - 2*p + 2*p*cos (2*π*(arccos (c x) / (2*π))) = x := by
    rw [mul_div_cancel₀ _ (by positivity), cos_arccos (inside x hx).1.le (inside x hx).2.le]
    simp only [c]
    field_simp
    ring
  have center (y : ℝ) : c (1 - 2*p + 2*p*y) = y := by
    simp only [c]
    field_simp
    ring
  have first (u : ℝ) (hu : u ∈ Ioo (0:ℝ) (1/2)) :
      1 - 2*p + 2*p*cos (2*π*u) ∈ Ioo (1 - 4*p) 1 ∧
      arccos (c (1 - 2*p + 2*p*cos (2*π*u))) / (2*π) = u := by
    have h0 : 0 < 2*π*u := mul_pos (by positivity) hu.1
    have h1 : 2*π*u < π := by nlinarith [hu.2]
    have h2 : cos (2*π*u) < 1 := by
      rw [← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0
    have h3 : -1 < cos (2*π*u) := by
      rw [← cos_pi]
      exact cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [center, arccos_cos h0.le h1.le, mul_div_cancel_left₀ _ (by positivity)]
  have hm := lazyFactor_measurable p
  have h1 : (volume.restrict (Ioo 0 (1/2))).map (lazyFactor p) =
      (volume.restrict (Ioo (1 - 4*p) 1)).withDensity fun x =>
        ENNReal.ofReal (1 / (2 * (π * √((1 - x) * (x - (1 - 4*p)))))) := by
    refine branch hm measurableSet_Ioo deriv (fun x _ => size x)
      (fun x hx => ⟨range x hx, ?_⟩) fun u hu => ?_
    · rw [lazyFactor_eq, inverse x hx]
    · rw [lazyFactor_eq]
      exact first u hu
  have h2 : (volume.restrict (Ioo (1/2) 1)).map (lazyFactor p) =
      (volume.restrict (Ioo (1 - 4*p) 1)).withDensity fun x =>
        ENNReal.ofReal (1 / (2 * (π * √((1 - x) * (x - (1 - 4*p)))))) := by
    have flip (u : ℝ) : cos (2*π*(1 - u)) = cos (2*π*u) := by
      rw [mul_sub, mul_one, cos_two_pi_sub]
    refine branch (h := fun x => 1 - arccos (c x) / (2*π)) hm measurableSet_Ioo
      (fun x hx => (deriv x hx).const_sub 1) (fun x _ => by rw [abs_neg, size x])
      (fun x hx => ⟨?_, ?_⟩) fun u hu => ?_
    · have := range x hx
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · rw [lazyFactor_eq, flip, inverse x hx]
    · have h := first (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [flip] at h
      rw [lazyFactor_eq]
      exact ⟨h.1, by rw [h.2]; ring⟩
  rw [two_branches hm (fun x => by positivity) (by fun_prop) h1 h2]
  refine supported fun x => ?_
  rw [lazyDensity]
  congr 1
  have twice (y : ℝ) : 1 / y = 2 * (1 / (2 * y)) := by
    rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  exact twice _

end FiniteMath.WalkMore
