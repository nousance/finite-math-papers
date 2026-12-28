module

public import Review.LostSampleProof.Pairs
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-!
# Concentration of functions that change little with one draw
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostSample

variable {X : Type*} [Fintype X]
set_option linter.unusedSectionVars false

/-- Hoeffding's lemma for a finite law. -/
theorem hoeffding {P : X → ℝ} (P0 : ∀ x, 0 ≤ P x) (P1 : ∑ x, P x = 1) (h : X → ℝ) {r : ℝ}
    (hr : ∀ x y, h x - h y ≤ r) (s : ℝ) :
    ∑ x, P x * Real.exp (s * (h x - ∑ y, P y * h y)) ≤ Real.exp (s^2 * r^2 / 8) := by
  have ne : Nonempty X := by
    by_contra k
    rw [not_nonempty_iff] at k
    simp at P1
  let _ : MeasurableSpace X := ⊤
  let μ : Measure X := ∑ x, ENNReal.ofReal (P x) • Measure.dirac x
  have int (g : X → ℝ) : ∫ x, g x ∂μ = ∑ x, P x * g x := by
    simp only [μ]
    rw [integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (P0 x), smul_eq_mul]
    · intro x _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have pμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => P0 x), P1, ENNReal.ofReal_one]
  obtain ⟨a, ha⟩ := Finite.exists_min h
  obtain ⟨b, hb⟩ := Finite.exists_max h
  have sub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := h) (a := h a) (b := h b)
    (measurable_from_top.aemeasurable) (.of_forall fun x => ⟨ha x, hb x⟩)
  have m := sub.mgf_le s
  rw [ProbabilityTheory.mgf, int, int] at m
  refine m.trans (Real.exp_le_exp.mpr ?_)
  have ab : 0 ≤ h b - h a := sub_nonneg.mpr (ha b)
  have e : (((‖h b - h a‖₊ / 2) ^ 2 : NNReal) : ℝ) = (h b - h a)^2/4 := by
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg ab]
    ring
  rw [e]
  have q : (h b - h a)^2 ≤ r^2 := pow_le_pow_left₀ ab (hr b a) 2
  have := mul_le_mul_of_nonneg_right q (sq_nonneg s)
  linarith

theorem draws_cons (P : X → ℝ) {N : ℕ} (x : X) (y : Fin N → X) :
    draws P (Fin.cons x y : Fin (N+1) → X) = P x * draws P y := by
  simp [draws, Fin.prod_univ_succ]

theorem sum_cons {N : ℕ} (F : (Fin (N+1) → X) → ℝ) :
    ∑ z, F z = ∑ y : Fin N → X, ∑ x, F (Fin.cons x y) := by
  rw [← (Fin.consEquiv fun _ : Fin (N+1) => X).sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- The exponential moment of a function that changes by at most r with each draw. -/
theorem moment_generating {P : X → ℝ} (P0 : ∀ x, 0 ≤ P x) (P1 : ∑ x, P x = 1) {r : ℝ} (s : ℝ) :
    ∀ {N : ℕ} (Z : (Fin N → X) → ℝ), (∀ i z x y, Z (Function.update z i x) -
        Z (Function.update z i y) ≤ r) →
      ∑ z, draws P z * Real.exp (s * (Z z - ∑ w, draws P w * Z w)) ≤
        Real.exp (N * (s^2 * r^2 / 8)) := by
  intro N
  induction N with
  | zero =>
    intro Z _
    simp [draws]
  | succ N ih =>
    intro Z hZ
    let Y (y : Fin N → X) : ℝ := ∑ x, P x * Z (Fin.cons x y)
    have mean : ∑ w, draws P w * Z w = ∑ y, draws P y * Y y := by
      rw [sum_cons]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [draws_cons]
      ring
    have hY (i) (z : Fin N → X) (x y) : Y (Function.update z i x) - Y (Function.update z i y) ≤ r := by
      simp only [Y]
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ t, P t * r := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [← mul_sub, Fin.cons_update, Fin.cons_update]
            exact mul_le_mul_of_nonneg_left (hZ _ _ _ _) (P0 t)
        _ = r := by rw [← Finset.sum_mul, P1, one_mul]
    rw [sum_cons, mean]
    set E := ∑ y, draws P y * Y y with hE
    calc _ = ∑ y, draws P y * Real.exp (s * (Y y - E)) *
          ∑ x, P x * Real.exp (s * (Z (Fin.cons x y) - Y y)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have : Real.exp (s * (Z (Fin.cons x y) - E)) = Real.exp (s * (Y y - E)) *
              Real.exp (s * (Z (Fin.cons x y) - Y y)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [draws_cons, this]
          ring
      _ ≤ ∑ y, draws P y * Real.exp (s * (Y y - E)) * Real.exp (s^2 * r^2 / 8) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (draws_nonneg P0 y) (Real.exp_pos _).le)
          refine hoeffding P0 P1 (fun x => Z (Fin.cons x y)) (fun x x' => ?_) s
          have := hZ 0 (Fin.cons x y) x x'
          rwa [Fin.update_cons_zero, Fin.update_cons_zero] at this
      _ ≤ Real.exp (N * (s^2 * r^2 / 8)) * Real.exp (s^2 * r^2 / 8) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (ih Y hY) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Deviations above the mean. -/
theorem tail {P : X → ℝ} (P0 : ∀ x, 0 ≤ P x) (P1 : ∑ x, P x = 1) {N : ℕ} (hN : 1 ≤ N)
    (Z : (Fin N → X) → ℝ) (hZ : ∀ i z x y, Z (Function.update z i x) -
        Z (Function.update z i y) ≤ 1/N) {t : ℝ} (ht : 0 < t) :
    (∑ z with ∑ w, draws P w * Z w + t < Z z, draws P z) ≤ Real.exp (-2 * N * t^2) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  set E := ∑ w, draws P w * Z w with hE
  have g := moment_generating P0 P1 (4*N*t) Z hZ
  have pt (z) (hz : z ∈ univ.filter fun z => E + t < Z z) :
      draws P z ≤ Real.exp (-(4*N*t*t)) * (draws P z * Real.exp (4*N*t * (Z z - E))) := by
    have h := (Finset.mem_filter.mp hz).2
    have h1 : 1 ≤ Real.exp (-(4*N*t*t)) * Real.exp (4*N*t * (Z z - E)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : 0 ≤ 4*N*t * (Z z - E - t) := by
        have : 0 ≤ Z z - E - t := by linarith
        positivity
      linarith
    have := mul_le_mul_of_nonneg_left h1 (draws_nonneg P0 z)
    linarith
  refine (Finset.sum_le_sum pt).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun z _ _ => mul_nonneg (draws_nonneg P0 z) (Real.exp_pos _).le).trans g)
    (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

end LostSample
