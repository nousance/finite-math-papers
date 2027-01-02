module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Gaussian integrals over the torus dimension. -/

noncomputable section
namespace BallsBalance
open Finset MeasureTheory Matrix
open scoped Real

variable {r : ℕ}

def nrm (θ : Fin r → ℝ) : ℝ := ∑ a, θ a ^ 2

theorem nrm_nonneg (θ : Fin r → ℝ) : 0 ≤ nrm θ := sum_nonneg fun _ _ => sq_nonneg _

@[fun_prop] theorem nrm_cont : Continuous (nrm (r := r)) := by unfold nrm; fun_prop

theorem exp_nrm (c : ℝ) (θ : Fin r → ℝ) : Real.exp (-(c * nrm θ)) = ∏ a, Real.exp (-c * θ a ^ 2) := by
  rw [← Real.exp_sum]; congr 1; unfold nrm; rw [mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem gauss_integrable {c : ℝ} (hc : 0 < c) : Integrable fun θ : Fin r → ℝ => Real.exp (-(c * nrm θ)) := by
  simp_rw [exp_nrm]
  exact Integrable.fintype_prod (f := fun _ : Fin r => fun x : ℝ => Real.exp (-c * x ^ 2))
    (fun _ => integrable_exp_neg_mul_sq hc)

theorem gauss_integral (c : ℝ) : ∫ θ : Fin r → ℝ, Real.exp (-(c * nrm θ)) = √(π / c) ^ r := by
  simp_rw [exp_nrm]
  rw [integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-c * x ^ 2)), integral_gaussian,
    Fintype.card_fin]

/-- A Gaussian with a matrix. -/
theorem gauss_matrix (B : Matrix (Fin r) (Fin r) ℝ) (hB : B.det ≠ 0) (c : ℝ) :
    ∫ θ : Fin r → ℝ, Real.exp (-(c * nrm (B *ᵥ θ))) = |B.det|⁻¹ * √(π / c) ^ r := by
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hB
  have m : Measurable (B.mulVecLin : (Fin r → ℝ) → Fin r → ℝ) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have e : ∫ θ : Fin r → ℝ, Real.exp (-(c * nrm (B *ᵥ θ))) =
      ∫ θ, Real.exp (-(c * nrm θ)) ∂(Measure.map B.mulVecLin volume) := by
    rw [integral_map m.aemeasurable (by fun_prop)]; rfl
  rw [e, h, integral_smul_measure, gauss_integral, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv]

/-- The Gaussian average of a function bounded by a quadratic. -/
theorem quad_le {c x : ℝ} (hc : 0 < c) : x * Real.exp (-(c * x)) ≤ 2 / c * Real.exp (-(c / 2 * x)) := by
  have h := Real.add_one_le_exp (c / 2 * x)
  have e : Real.exp (-(c * x)) = Real.exp (-(c / 2 * x)) * Real.exp (-(c / 2 * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have p := Real.exp_pos (-(c / 2 * x))
  have q : Real.exp (c / 2 * x) * Real.exp (-(c / 2 * x)) = 1 := by rw [← Real.exp_add]; simp
  rw [e]
  have k : x * Real.exp (-(c / 2 * x)) ≤ 2 / c := by
    rw [le_div_iff₀ hc]; nlinarith
  calc _ = x * Real.exp (-(c / 2 * x)) * Real.exp (-(c / 2 * x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right k p.le

theorem quart_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-(c * x)) ≤ 8 / c ^ 2 * Real.exp (-(c / 4 * x)) := by
  have h1 := quad_le (x := x) hc
  have h2 := quad_le (x := x) (show 0 < c / 2 by positivity)
  calc _ = x * (x * Real.exp (-(c * x))) := by ring
    _ ≤ x * (2 / c * Real.exp (-(c / 2 * x))) := mul_le_mul_of_nonneg_left h1 hx
    _ = 2 / c * (x * Real.exp (-(c / 2 * x))) := by ring
    _ ≤ 2 / c * (2 / (c / 2) * Real.exp (-(c / 2 / 2 * x))) := by gcongr
    _ = _ := by rw [show c / 2 / 2 = c / 4 by ring]; field_simp; ring

/-- The torus as a cube. -/
def cube (r : ℕ) : Set (Fin r → ℝ) := Set.Icc (fun _ => -π) (fun _ => π)

theorem cube_compact : IsCompact (cube r) := isCompact_Icc
theorem cube_meas : MeasurableSet (cube r) := measurableSet_Icc
theorem cube_mem {θ : Fin r → ℝ} (h : θ ∈ cube r) (a : Fin r) : |θ a| ≤ π := abs_le.mpr ⟨h.1 a, h.2 a⟩

theorem cube_nrm {θ : Fin r → ℝ} (h : θ ∈ cube r) : nrm θ ≤ r * π ^ 2 := by
  refine (sum_le_card_nsmul _ _ (π ^ 2) fun a _ => ?_).trans (by simp)
  exact sq_le_sq' (abs_le.mp (cube_mem h a)).1 (abs_le.mp (cube_mem h a)).2

theorem out_nrm {θ : Fin r → ℝ} (h : θ ∉ cube r) : 1 ≤ nrm θ := by
  have : ∃ a, π < |θ a| := by
    by_contra c; push Not at c
    exact h ⟨fun a => (abs_le.mp (c a)).1, fun a => (abs_le.mp (c a)).2⟩
  obtain ⟨a, ha⟩ := this
  have h1 : θ a ^ 2 ≤ nrm θ := single_le_sum (f := fun a => θ a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
  have : 1 ≤ |θ a| := by linarith [Real.one_le_pi_div_two, Real.pi_pos]
  rw [← sq_abs] at h1; nlinarith

/-- An integral over the cube of something below a constant times a Gaussian. -/
theorem cube_le {f : (Fin r → ℝ) → ℝ} {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    (h : ∀ θ ∈ cube r, |f θ| ≤ K * Real.exp (-(c * nrm θ))) :
    |∫ θ in cube r, f θ| ≤ K * √(π / c) ^ r := by
  have i := (gauss_integrable (r := r) hc).const_mul K
  calc |∫ θ in cube r, f θ| ≤ ∫ θ in cube r, K * Real.exp (-(c * nrm θ)) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le i.integrableOn
          ((ae_restrict_iff' cube_meas).mpr (.of_forall fun θ hθ => h θ hθ))
    _ ≤ ∫ θ, K * Real.exp (-(c * nrm θ)) :=
        setIntegral_le_integral i (.of_forall fun θ => by positivity)
    _ = _ := by rw [integral_const_mul, gauss_integral]

end BallsBalance
