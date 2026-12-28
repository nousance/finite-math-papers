module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The largest of several random signed sums
-/

noncomputable section
open Finset
open scoped Classical
namespace LostSample

def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The signed sum. -/
def signed {N : ℕ} (e : Fin N → Bool) (v : Fin N → ℝ) : ℝ := ∑ i, sign (e i) * v i

/-- Mean over all signs. -/
def mean {N : ℕ} (Z : (Fin N → Bool) → ℝ) : ℝ := (∑ e, Z e) / 2^N

theorem mean_mono {N : ℕ} {Z W : (Fin N → Bool) → ℝ} (h : ∀ e, Z e ≤ W e) : mean Z ≤ mean W :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun e _ => h e) (by positivity)

theorem mean_add {N : ℕ} (Z W : (Fin N → Bool) → ℝ) : mean (fun e => Z e + W e) = mean Z + mean W := by
  simp only [mean, Finset.sum_add_distrib, add_div]

theorem mean_mul {N : ℕ} (a : ℝ) (Z : (Fin N → Bool) → ℝ) : mean (fun e => a * Z e) = a * mean Z := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_const {N : ℕ} (a : ℝ) : mean (fun _ : Fin N → Bool => a) = a := by
  simp [mean]

theorem mean_sum {N : ℕ} {I : Type*} (s : Finset I) (Z : I → (Fin N → Bool) → ℝ) :
    mean (fun e => ∑ i ∈ s, Z i e) = ∑ i ∈ s, mean (Z i) := by
  simp only [mean]
  rw [Finset.sum_comm, Finset.sum_div]

theorem mean_exp {N : ℕ} (v : Fin N → ℝ) :
    mean (fun e => Real.exp (signed e v)) ≤ Real.exp ((∑ i, v i ^ 2) / 2) := by
  have e1 : ∑ e : Fin N → Bool, Real.exp (signed e v) = ∏ i, (2 * Real.cosh (v i)) := by
    have h (i : Fin N) : 2 * Real.cosh (v i) = ∑ b : Bool, Real.exp (sign b * v i) := by
      rw [Fintype.sum_bool, Real.cosh_eq]
      simp [sign]
      ring
    simp only [h, signed, Real.exp_sum]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [mean, e1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_div_cancel_left₀ _ (by positivity), Finset.sum_div, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) fun i _ => Real.cosh_le_exp_half_sq _

/-- The mean of the largest absolute value of several signed sums. -/
theorem largest_sum {N : ℕ} {V : Type*} [Fintype V] [Nonempty V] (v : V → Fin N → ℝ) {s κ a : ℝ}
    (hs : ∀ q, ∑ i, v q i ^ 2 ≤ s) (a0 : 0 < a) (hκ : 2 * (Fintype.card V : ℝ) ≤ Real.exp κ) :
    mean (fun e => ⨆ q, |signed e (v q)|) ≤ (κ + 1) / a + a * s / 2 := by
  set B := κ / a + a * s / 2 with hB
  have aB : a * B = κ + a^2 * s / 2 := by rw [hB]; field_simp
  have pt (e : Fin N → Bool) : ⨆ q, |signed e (v q)| ≤ B + 1/a * (Real.exp (-(a*B)) *
      ∑ q, (Real.exp (signed e (fun i => a * v q i)) + Real.exp (signed e (fun i => -a * v q i)))) := by
    refine ciSup_le fun q => ?_
    have sc (r : ℝ) : signed e (fun i => r * v q i) = r * signed e (v q) := by
      simp only [signed, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h1 : Real.exp (a * |signed e (v q)|) ≤ ∑ q, (Real.exp (signed e (fun i => a * v q i)) +
        Real.exp (signed e (fun i => -a * v q i))) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun q => Real.exp (signed e (fun i => a * v q i)) +
        Real.exp (signed e (fun i => -a * v q i))) (fun _ _ => by positivity) (Finset.mem_univ q))
      rw [sc, sc]
      rcases abs_choice (signed e (v q)) with h | h <;> rw [h]
      · linarith [Real.exp_pos (-a * signed e (v q))]
      · rw [show a * -signed e (v q) = -a * signed e (v q) by ring]
        linarith [Real.exp_pos (a * signed e (v q))]
    have h2 := Real.add_one_le_exp (a * |signed e (v q)| - a*B)
    rw [sub_eq_neg_add, Real.exp_add] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(a*B))).le
    have h4 : a * |signed e (v q)| - a*B ≤ Real.exp (-(a*B)) * ∑ q,
        (Real.exp (signed e (fun i => a * v q i)) + Real.exp (signed e (fun i => -a * v q i))) := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1/a)
    have h6 : 1/a * (a * |signed e (v q)| - a*B) = |signed e (v q)| - B := by field_simp
    linarith
  refine (mean_mono pt).trans ?_
  rw [mean_add, mean_const, mean_mul, mean_mul, mean_sum]
  have each (q) : mean (fun e => Real.exp (signed e (fun i => a * v q i)) +
      Real.exp (signed e (fun i => -a * v q i))) ≤ 2 * Real.exp (a^2 * s / 2) := by
    rw [mean_add]
    have p (r : ℝ) (hr : r^2 = a^2) : mean (fun e => Real.exp (signed e (fun i => r * v q i))) ≤
        Real.exp (a^2 * s / 2) := by
      refine (mean_exp _).trans (Real.exp_le_exp.mpr ?_)
      simp only [mul_pow, hr]
      rw [← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left (hs q) (sq_nonneg a)
      linarith
    linarith [p a rfl, p (-a) (by ring)]
  have all : ∑ q, mean (fun e => Real.exp (signed e (fun i => a * v q i)) +
      Real.exp (signed e (fun i => -a * v q i))) ≤ Real.exp (a*B) := by
    refine (Finset.sum_le_sum fun q _ => each q).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, aB, Real.exp_add]
    calc _ = 2 * (Fintype.card V : ℝ) * Real.exp (a^2 * s / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hκ (Real.exp_pos _).le
  have one : Real.exp (-(a*B)) * ∑ q, mean (fun e => Real.exp (signed e (fun i => a * v q i)) +
      Real.exp (signed e (fun i => -a * v q i))) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left all (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    simp
  have := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ 1/a)
  rw [add_div]
  linarith

end LostSample
