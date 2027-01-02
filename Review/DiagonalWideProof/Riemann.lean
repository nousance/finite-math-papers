module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-! # Lattice sums with Gaussian domination are Riemann sums -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset MeasureTheory Filter Topology
open scoped Classical

variable {D : ℕ}

/-- The lattice point below s y. -/
def fl (s : ℝ) (y : Fin D → ℝ) : Fin D → ℤ := fun i => ⌊s * y i⌋

theorem fl_meas (s : ℝ) : Measurable (fl (D := D) s) :=
  measurable_pi_iff.mpr fun i => Int.measurable_floor.comp (by fun_prop : Measurable fun y : Fin D → ℝ => s * y i)

theorem fl_cell {s : ℝ} (hs : 0 < s) (z : Fin D → ℤ) : fl s ⁻¹' {z} = Set.pi Set.univ fun i => Set.Ico ((z i : ℝ) / s) ((z i + 1) / s) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, fl, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, div_le_iff₀ hs, lt_div_iff₀ hs, mul_comm s]

theorem cell_vol {s : ℝ} (hs : 0 < s) (z : Fin D → ℤ) : (volume : Measure (Fin D → ℝ)).real (fl s ⁻¹' {z}) = (s ^ D)⁻¹ := by
  rw [fl_cell hs, measureReal_def, volume_pi_pi]
  simp only [Real.volume_Ico]
  have e : ∀ i : Fin D, ((z i : ℝ) + 1) / s - z i / s = s⁻¹ := fun i => by ring
  simp only [e, prod_const, card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), inv_pow]

/-- A lattice sum as an integral. -/
theorem sum_eq {s : ℝ} (hs : 0 < s) (F : (Fin D → ℤ) → ℝ) (hF : Integrable (fun y : Fin D → ℝ => F (fl s y))) :
    ∫ y : Fin D → ℝ, F (fl s y) = (s ^ D)⁻¹ * ∑' z, F z := by
  have m := fl_meas (D := D) s
  have mF : Measurable F := measurable_of_countable F
  have i2 : Integrable F (Measure.map (fl s) volume) := (integrable_map_measure mF.aestronglyMeasurable m.aemeasurable).mpr hF
  have := integral_map (μ := volume) m.aemeasurable (f := F) mF.aestronglyMeasurable
  rw [← this, integral_countable i2, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [map_measureReal_apply m (measurableSet_singleton z), cell_vol hs, smul_eq_mul]

theorem fl_near {s : ℝ} (hs : 1 ≤ s) (y : Fin D → ℝ) (i : Fin D) : |(fl s y i : ℝ) / s - y i| ≤ 1 / s := by
  have s0 : 0 < s := by linarith
  have h1 := Int.floor_le (s * y i)
  have h2 := Int.lt_floor_add_one (s * y i)
  have : (fl s y i : ℝ) / s - y i = ((fl s y i : ℝ) - s * y i) / s := by field_simp
  rw [this, abs_div, abs_of_pos s0]
  gcongr
  rw [abs_le]; constructor <;> simp only [fl] <;> linarith

/-- The dominating function. -/
def gau (c : ℝ) (y : Fin D → ℝ) : ℝ := Real.exp (-c * ∑ i, y i ^ 2)

theorem gau_int {c : ℝ} (hc : 0 < c) : Integrable (gau (D := D) c) := by
  have h : Integrable (fun y : Fin D → ℝ => ∏ i, Real.exp (-c * y i ^ 2)) :=
    Integrable.fintype_prod (f := fun _ (x : ℝ) => Real.exp (-c * x ^ 2)) fun _ => integrable_exp_neg_mul_sq hc
  refine h.congr (Eventually.of_forall fun y => ?_)
  rw [gau, mul_sum, Real.exp_sum]

theorem gau_fl {c s : ℝ} (hc : 0 < c) (hs : 1 ≤ s) (y : Fin D → ℝ) :
    gau c (fun i => (fl s y i : ℝ) / s) ≤ Real.exp (c * D) * gau (c / 2) y := by
  rw [gau, gau, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have k : ∀ i ∈ (univ : Finset (Fin D)), y i ^ 2 / 2 - 1 ≤ ((fl s y i : ℝ) / s) ^ 2 := by
    intro i _
    have h := fl_near hs y i
    have h1 : |(fl s y i : ℝ) / s - y i| ≤ 1 := h.trans (by rw [div_le_one (by linarith)]; exact hs)
    obtain ⟨a, b⟩ := abs_le.mp h1
    set x := (fl s y i : ℝ) / s
    nlinarith [sq_nonneg (2 * x - y i), sq_nonneg (x - y i)]
  have := sum_le_sum k
  rw [sum_sub_distrib, ← sum_div] at this
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
  nlinarith

/-- Riemann sums on the lattice of mesh 1/s_n. -/
theorem riemann {c C : ℝ} (hc : 0 < c) (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) (F : ℕ → (Fin D → ℤ) → ℝ) (f : (Fin D → ℝ) → ℝ)
    (dom : ∀ n z, |F n z| ≤ C * gau c fun i => (z i : ℝ) / s n)
    (lim : ∀ᵐ y : Fin D → ℝ, Tendsto (fun n => F n (fl (s n) y)) atTop (𝓝 (f y))) :
    Tendsto (fun n => (s n ^ D)⁻¹ * ∑' z, F n z) atTop (𝓝 (∫ y, f y)) := by
  have C0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (dom 0 0)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have meas : ∀ n, AEStronglyMeasurable (fun y : Fin D → ℝ => F n (fl (s n) y)) volume := fun n =>
    ((measurable_of_countable (F n)).comp (fl_meas (s n))).aestronglyMeasurable
  have bd : ∀ n, 1 ≤ s n → ∀ y : Fin D → ℝ, ‖F n (fl (s n) y)‖ ≤ C * Real.exp (c * D) * gau (c / 2) y := by
    intro n hn y
    rw [Real.norm_eq_abs]
    refine (dom n _).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (gau_fl hc hn y) C0
  have gi : Integrable (fun y : Fin D → ℝ => C * Real.exp (c * D) * gau (c / 2) y) := (gau_int (half_pos hc)).const_mul _
  have ev := hs.eventually_ge_atTop 1
  have t := tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := fun n y => F n (fl (s n) y)) (f := f) _
    (Eventually.of_forall meas) (ev.mono fun n hn => Eventually.of_forall (bd n hn)) gi lim
  refine t.congr' (ev.mono fun n hn => ?_)
  exact sum_eq (by linarith) (F n) (gi.mono' (meas n) (Eventually.of_forall (bd n hn)))

end DiagonalWide
