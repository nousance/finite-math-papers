module

public import Review.MarginPolyExtra.Bessel

@[expose] public section

/-! # The sharp radial comparison

We sharpen the estimates of MarginCostProof.Circle and MarginCostProof.Split.
Averaging over a phase interval of length 1/(2n) gives the single factor n. -/

noncomputable section
namespace MarginPoly.Sharp
open Finset MarginCost MeasureTheory
open scoped Real Classical

lemma J_lower_sharp {w : ℝ} (hw : 0 ≤ w) {m : ℝ} (hm : 1 ≤ m) (h : w ≤ m ^ 2) : Real.exp (-8) / 2 / m ≤ J w := by
  rw [J_eq]
  have h1 : 0 < m := by linarith
  set d := 1 / (2 * m) with hd
  have d0 : 0 < d := by positivity
  have d1 : d ≤ 1 / 2 := by
    rw [hd]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have cont : Continuous fun x : ℝ => Real.exp (-(w * (1 - Real.cos (2 * π * x)))) := by fun_prop
  calc Real.exp (-8) / 2 / m = ∫ _x in (0 : ℝ)..d, Real.exp (-8) := by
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
          have e : w * ((2 * π * d) ^ 2 / 2) = (π ^ 2 / 2) * (w / m ^ 2) := by
            rw [hd]; field_simp
          have : w / m ^ 2 ≤ 1 := (div_le_one (by positivity)).2 h
          have p2 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
          rw [e]
          have q : 0 ≤ w / m ^ 2 := by positivity
          nlinarith
        linarith
    _ ≤ _ := by
        apply intervalIntegral.integral_mono_interval (by norm_num) d0.le d1
        · exact Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
        · exact cont.intervalIntegrable _ _

lemma modulus_sharp {w : ℝ} (hw : 0 ≤ w) (z : ℂ) (B : ℝ) (hz : ‖z‖ ≤ B) (hB : 1 ≤ B) (h : w ≤ B) :
    Real.exp (-(w * (B - ‖z‖))) ≤ 2 * Real.exp 8 * B *
      ∫ s : T, Real.exp (-(w * (B - (e s * z).re))) := by
  obtain ⟨a, ha⟩ := exists_phase z
  have shift : ∫ s : T, Real.exp (-(w * (B - (e s * z).re))) =
      ∫ s : T, Real.exp (-(w * (B - (e s * ‖z‖).re))) := by
    rw [← integral_add_right_eq_self _ a]
    congr 1; funext s
    rw [e_add, mul_assoc, ← ha]
  have wz : 0 ≤ w * ‖z‖ := by positivity
  have fac : ∫ s : T, Real.exp (-(w * (B - (e s * ‖z‖).re))) =
      Real.exp (-(w * (B - ‖z‖))) * J (w * ‖z‖) := by
    unfold J
    rw [← integral_const_mul]
    congr 1; funext s
    rw [← Real.exp_add]
    congr 1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [shift, fac]
  have low := J_lower_sharp wz hB (by rw [sq]; gcongr)
  have one : 1 ≤ 2 * Real.exp 8 * B * J (w * ‖z‖) := by
    have h1 : 0 < B := by linarith
    calc (1 : ℝ) = 2 * Real.exp 8 * B * (Real.exp (-8) / 2 / B) := by
          have : Real.exp 8 * Real.exp (-8) = 1 := by rw [← Real.exp_add]; simp
          field_simp
          linarith
      _ ≤ _ := by gcongr
  nlinarith [Real.exp_pos (-(w * (B - ‖z‖)))]

lemma side_sharp {m : ℕ} {w : ℝ} (hw : 0 ≤ w) (hm : (1 : ℝ) ≤ m) (h : w ≤ m) :
    side m w ≤ 2 * Real.exp 8 * m * J w ^ m := by
  have cont : Continuous fun q : (Fin m → T) × T =>
      Real.exp (-(w * (m - (e q.2 * MarginCost.total q.1).re))) := by fun_prop
  calc side m w ≤ ∫ y : Fin m → T, 2 * Real.exp 8 * m *
        ∫ s : T, Real.exp (-(w * (m - (e s * MarginCost.total y).re))) := by
        apply integral_mono
        · exact integrable_of_continuous (by fun_prop)
        · exact ((integrable_of_continuous (μ := volume.prod volume) cont).integral_prod_left).const_mul _
        · intro y
          exact modulus_sharp hw _ _ (total_norm_le y) hm h
    _ = 2 * Real.exp 8 * m *
        ∫ s : T, ∫ y : Fin m → T, Real.exp (-(w * (m - (e s * MarginCost.total y).re))) := by
        rw [integral_const_mul, integral_integral_swap]
        exact integrable_of_continuous cont
    _ = _ := by
        congr 1
        have : ∀ s : T, ∫ y : Fin m → T, Real.exp (-(w * (m - (e s * MarginCost.total y).re))) = J w ^ m := by
          intro s
          rw [← flat_side, ← integral_add_right_eq_self (μ := (volume : Measure (Fin m → T)))
            (fun y => Real.exp (-(w * (m - (MarginCost.total y).re)))) (fun _ => s)]
          congr 1; funext y
          rw [← total_shift]; rfl
        rw [integral_congr_ae (Filter.Eventually.of_forall this)]
        simp

/-- The product kernel depends, after the exponential upper bound, only
on the modulus of the sum of the row phases. -/
lemma radial {M : ℕ} (p : ℝ) (y : Fin M → T) :
    Psi p y ≤ Real.exp (-(p * (1 - p) * (M - ‖MarginCost.total y‖))) *
      J (p * (1 - p) * ‖MarginCost.total y‖) := by
  have h1 : Psi p y ≤ ∫ u : T, Real.exp (-(p * (1 - p) * (M - (MarginCost.total y * e u).re))) := by
    apply integral_mono (integrable_of_continuous (by fun_prop))
      (integrable_of_continuous (by fun_prop))
    intro u
    calc ∏ i, K p (y i + u) ≤ ∏ i, Real.exp (-(p * (1 - p) * (1 - (e (y i + u)).re))) :=
          prod_le_prod₀ (fun _ _ => K_nonneg _ _) fun _ _ => K_le _ _
      _ = _ := by
          rw [← Real.exp_sum]
          congr 1
          simp [MarginCost.total, sum_neg_distrib, ← mul_sum, e_add, sum_mul]
  obtain ⟨a, ha⟩ := exists_phase (MarginCost.total y)
  refine h1.trans (le_of_eq ?_)
  rw [← integral_add_right_eq_self _ a, J, ← integral_const_mul]
  congr 1
  funext x
  rw [e_add, show MarginCost.total y * (e x * e a) = e x * (e a * MarginCost.total y) by ring,
    ← ha, ← Real.exp_add]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

end MarginPoly.Sharp
