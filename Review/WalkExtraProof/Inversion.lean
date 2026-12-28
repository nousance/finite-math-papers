module

public import FiniteMath.LazyWalk.LazyBase
public import Review.WalkExtraProof.Angle

@[expose] public section

/-!
# Fourier inversion for one row

The probability of a sum of integer steps is an average over the circle. For steps
of a common size this gives the two angular integrals.
-/

noncomputable section
namespace FiniteMath.WalkExtra

open Real Finset intervalIntegral
open scoped Classical
open LazyWalk (Bit Step sign jump weight signMass lazyMass)

theorem circle (m : ℤ) :
    ∫ t in (0:ℝ)..2*π, Complex.exp (Complex.I * m * t) = if m = 0 then 2*(π:ℂ) else 0 := by
  split
  · next h => simp [h]
  · next h =>
    have hc : Complex.I * m ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.I * m * ((2*π : ℝ) : ℂ) = m * (2 * π * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    simp

variable {I D : Type} [Fintype I] [Fintype D]

/-- The mass of the event that the integer steps a i * v (y i) add up to s. -/
def eventMass (w : D → ℝ) (v : D → ℤ) (a : I → ℤ) (s : ℤ) : ℝ :=
  ∑ y : I → D, (∏ i, w (y i)) * if ∑ i, a i * v (y i) = s then 1 else 0

def symbol (w : D → ℝ) (v : D → ℤ) (θ : ℝ) : ℂ :=
  ∑ d, (w d : ℂ) * Complex.exp (Complex.I * v d * θ)

theorem inversion (w : D → ℝ) (v : D → ℤ) (a : I → ℤ) (s : ℤ) :
    ∫ t in (0:ℝ)..2*π, Complex.exp (Complex.I * (-s : ℤ) * t) * ∏ i, symbol w v (a i * t) =
      2 * π * (eventMass w v a s : ℂ) := by
  have expand (t : ℝ) : Complex.exp (Complex.I * (-s : ℤ) * t) * ∏ i, symbol w v (a i * t) =
      ∑ y : I → D, ((∏ i, w (y i) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((∑ i, a i * v (y i) - s : ℤ) : ℂ) * t) := by
    simp only [symbol]
    rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, ← Complex.exp_sum, mul_left_comm, ← Complex.exp_add]
    push_cast
    congr 2
    rw [sub_eq_add_neg, mul_add, add_mul, mul_sum, sum_mul, add_comm]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  simp_rw [expand]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, circle]
    rw [eventMass]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [sub_eq_zero]
    split
    · simp; ring
    · simp
  · intro y _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Each fair step has weight one half. -/
theorem fair_symbol (θ : ℝ) : symbol (fun _ : Bit => (1/2:ℝ)) sign θ = (cos θ : ℂ) := by
  have h : ∀ f : Bit → ℂ, ∑ d, f d = f 0 + f 1 := Fin.sum_univ_two
  have h0 : sign 0 = -1 := by decide
  have h1 : sign 1 = 1 := by decide
  rw [symbol, h, h0, h1, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

theorem lazy_symbol (p θ : ℝ) : symbol (weight p) jump θ = ((1 - 2*p + 2*p*cos θ : ℝ) : ℂ) := by
  have h : ∀ f : Bit → ℂ, ∑ d, f d = f 0 + f 1 := Fin.sum_univ_two
  have h0 : sign 0 = -1 := by decide
  have h1 : sign 1 = 1 := by decide
  rw [symbol, Fintype.sum_option, h]
  simp only [weight, jump, h0, h1]
  push_cast
  rw [Complex.cos]
  have e0 : Complex.I * 0 * (θ:ℂ) = 0 := by ring
  have e1 : Complex.I * (-1) * (θ:ℂ) = -(θ:ℂ) * Complex.I := by ring
  have e2 : Complex.I * 1 * (θ:ℂ) = (θ:ℂ) * Complex.I := by ring
  rw [e0, e1, e2, Complex.exp_zero]
  ring

/-- A function with the symmetries of cos² has four equal quarters. -/
theorem quarters {g : ℝ → ℝ} (hg : Continuous g) (shift : ∀ x, g (x+π) = g x)
    (reflect : ∀ x, g (π-x) = g x) :
    ∫ x in (0:ℝ)..2*π, g x = 4 * ∫ x in (0:ℝ)..π/2, g x := by
  have hi (a b : ℝ) : IntervalIntegrable g MeasureTheory.volume a b := hg.intervalIntegrable a b
  have h₁ : ∫ x in π..2*π, g x = ∫ x in (0:ℝ)..π, g x := by
    have h := integral_comp_add_right (a := 0) (b := π) g π
    simp only [shift] at h
    rw [h]; ring_nf
  have h₂ : ∫ x in π/2..π, g x = ∫ x in (0:ℝ)..π/2, g x := by
    have h := integral_comp_sub_left (a := 0) (b := π/2) g π
    simp only [reflect] at h
    rw [h]; ring_nf
  have h₃ := integral_add_adjacent_intervals (hi 0 π) (hi π (2*π))
  have h₄ := integral_add_adjacent_intervals (hi 0 (π/2)) (hi (π/2) π)
  linarith

theorem fair_circle (n : ℕ) : ∫ t in (0:ℝ)..2*π, |cos t|^n = 4 * fairInt n := by
  rw [quarters (by fun_prop) (fun x => by rw [cos_add_pi, abs_neg])
    (fun x => by rw [cos_pi_sub, abs_neg]), fairInt]
  congr 1
  refine integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le (by positivity)] at hx
  rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩)]

theorem lazy_circle (p : ℝ) (n : ℕ) :
    ∫ t in (0:ℝ)..2*π, (1 - 2*p + 2*p*cos t)^n = 4 * lazyInt p n := by
  have hl := lazy_continuous p
  have hq := quarters (g := fun ψ => lazy p ψ^n) (by fun_prop)
    (fun x => by simp only [lazy, sin_add_pi, neg_sq]) (fun x => by simp only [lazy, sin_pi_sub])
  have hc : Continuous fun ψ => lazy p ψ^n := by fun_prop
  have hhalf : ∫ x in (0:ℝ)..2*π, lazy p x^n = 2 * ∫ x in (0:ℝ)..π, lazy p x^n := by
    have h := integral_comp_add_right (a := 0) (b := π) (fun x => lazy p x^n) π
    have hper : ∀ x, lazy p (x+π) = lazy p x := fun x => by simp only [lazy, sin_add_pi, neg_sq]
    simp only [hper] at h
    have h₃ := integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
      (hc.intervalIntegrable π (2*π) (μ := MeasureTheory.volume))
    rw [← h₃, h, ← two_mul π]
    ring_nf
  have hsub := mul_integral_comp_mul_left (a := 0) (b := π)
    (f := fun t => (1 - 2*p + 2*p*cos t)^n) 2
  rw [mul_zero] at hsub
  rw [← hsub]
  have he : ∀ x, (1 - 2*p + 2*p*cos (2*x))^n = lazy p x^n := by
    intro x
    rw [cos_two_mul, cos_sq', lazy]
    ring_nf
  simp only [he]
  rw [← hhalf, hq, lazyInt]

/-- Entries zero or ±1. -/
def Units (a : I → ℤ) : Prop := ∀ i, a i = 0 ∨ a i = 1 ∨ a i = -1

def support (a : I → ℤ) : ℕ := (univ.filter fun i => a i ≠ 0).card

theorem prod_support {a : I → ℤ} (f : ℤ → ℝ) (x : ℝ) (h0 : f 0 = 1)
    (h1 : ∀ i, a i ≠ 0 → f (a i) = x) : ∏ i, f (a i) = x ^ support a := by
  rw [support, ← prod_const, ← prod_filter_mul_prod_filter_not univ (fun i => a i ≠ 0)]
  have hrest : ∏ i with ¬ a i ≠ 0, f (a i) = 1 := prod_eq_one fun i hi => by
    have := (mem_filter.mp hi).2
    push Not at this
    rw [this, h0]
  rw [prod_congr rfl fun i hi => h1 i (mem_filter.mp hi).2, hrest, mul_one]

theorem fair_event_le {a : I → ℤ} (ha : Units a) (s : ℤ) :
    π/2 * eventMass (fun _ : Bit => (1/2:ℝ)) sign a s ≤ fairInt (support a) := by
  have h := inversion (fun _ : Bit => (1/2:ℝ)) sign a s
  have hn : ‖∫ t in (0:ℝ)..2*π, Complex.exp (Complex.I * (-s : ℤ) * t) *
      ∏ i, symbol (fun _ : Bit => (1/2:ℝ)) sign (a i * t)‖ ≤
      ∫ t in (0:ℝ)..2*π, |cos t|^support a := by
    refine (norm_integral_le_integral_norm (by positivity)).trans_eq ?_
    refine integral_congr fun t _ => ?_
    simp only [fair_symbol, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
    have he : ‖Complex.exp (Complex.I * (-s : ℤ) * t)‖ = 1 := by
      rw [show Complex.I * ((-s : ℤ) : ℂ) * (t:ℂ) = ((-s * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [he, one_mul]
    refine prod_support (fun z => |cos (z * t)|) _ (by simp) fun i hi => ?_
    rcases ha i with h | h | h
    · exact absurd h hi
    · simp [h]
    · simp [h]
  rw [h, fair_circle] at hn
  have h2 : ‖(2 * π * (eventMass (fun _ : Bit => (1/2:ℝ)) sign a s : ℂ) : ℂ)‖ =
      2 * π * |eventMass (fun _ : Bit => (1/2:ℝ)) sign a s| := by
    simp [abs_of_pos pi_pos]
  rw [h2] at hn
  nlinarith [le_abs_self (eventMass (fun _ : Bit => (1/2:ℝ)) sign a s), pi_pos]

/-- With an even number of nonzero steps, target zero attains the fair bound. -/
theorem fair_event_even {a : I → ℤ} (ha : Units a) (he : Even (support a)) :
    π/2 * eventMass (fun _ : Bit => (1/2:ℝ)) sign a 0 = fairInt (support a) := by
  have h := inversion (fun _ : Bit => (1/2:ℝ)) sign a 0
  have hi : ∫ t in (0:ℝ)..2*π, Complex.exp (Complex.I * (-0 : ℤ) * t) *
      ∏ i, symbol (fun _ : Bit => (1/2:ℝ)) sign (a i * t) =
      ((∫ t in (0:ℝ)..2*π, |cos t|^support a : ℝ) : ℂ) := by
    rw [← integral_ofReal]
    refine integral_congr fun t _ => ?_
    simp only [fair_symbol]
    rw [he.pow_abs, ← prod_support (a := a) (fun z => cos (z * t)) (cos t) (by simp) fun i hi => ?_]
    · push_cast; simp
    · rcases ha i with h | h | h
      · exact absurd h hi
      · simp [h]
      · simp [h]
  rw [hi, fair_circle] at h
  have h' : 4 * fairInt (support a) = 2 * π * eventMass (fun _ : Bit => (1/2:ℝ)) sign a 0 := by
    exact_mod_cast h
  linarith

theorem lazy_event (p : ℝ) {a : I → ℤ} (ha : Units a) :
    π/2 * eventMass (weight p) jump a 0 = lazyInt p (support a) := by
  have h := inversion (weight p) jump a 0
  have hi : ∫ t in (0:ℝ)..2*π, Complex.exp (Complex.I * (-0 : ℤ) * t) *
      ∏ i, symbol (weight p) jump (a i * t) =
      ((∫ t in (0:ℝ)..2*π, (1 - 2*p + 2*p*cos t)^support a : ℝ) : ℂ) := by
    rw [← integral_ofReal]
    refine integral_congr fun t _ => ?_
    simp only [lazy_symbol]
    rw [← prod_support (a := a) (fun z => 1 - 2*p + 2*p*cos (z * t)) _ (by simp) fun i hi => ?_]
    · push_cast; simp
    · rcases ha i with h | h | h
      · exact absurd h hi
      · simp [h]
      · simp [h]
  rw [hi, lazy_circle] at h
  have h' : 4 * lazyInt p (support a) = 2 * π * eventMass (weight p) jump a 0 := by
    exact_mod_cast h
  linarith

end FiniteMath.WalkExtra
