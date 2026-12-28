module

public import Review.ExpansionProof.Law
public import Review.ExpansionProof.LargeDecay
public import Review.ExpansionProof.LargePrimeTest

@[expose] public section

/-! # Averaging the large-prime test over an old square and a fresh word -/

noncomputable section
namespace FiniteMath.Boundary.Large

open Finset
open scoped Classical

variable {j m l : ℕ} {r p b c d e z : ℝ}

private lemma missed_mass_all (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (h : r + p + b = 1) (hz : 0 < z) (x : Sample j j) :
    (∑ y : Word j, if missed z (mat x) (vector y) then colMass r p b y else 0) ≤
      (if ¬ full (mat x) then (1 : ℝ) else 0) + (if modularBad r p b c x then 1 else 0) +
      (j : ℝ) ^ 2 * max (16 / z) (Real.exp (-(c * j))) := by
  have htotal : (∑ y : Word j, if missed z (mat x) (vector y) then colMass r p b y else 0) ≤ 1 := by
    refine le_trans ?_ (colMass_sum h j).le
    apply sum_le_sum
    intro y _
    split
    · exact le_rfl
    · exact colMass_nonneg hr hp hb y
  have hnn : 0 ≤ (j : ℝ) ^ 2 * max (16 / z) (Real.exp (-(c * j))) := by positivity
  by_cases hfull : full (mat x)
  · rw [ite_eq_right (not_not.mpr hfull), zero_add]
    by_cases hgood : modularBad r p b c x
    · rw [ite_eq_left hgood]
      exact htotal.trans (le_add_of_nonneg_right hnn)
    · rw [ite_eq_right hgood, zero_add]
      exact missed_mass_le hfull hgood (colMass_nonneg hr hp hb) hz
  · rw [ite_eq_left hfull]
    exact htotal.trans ((le_add_of_nonneg_right (by split <;> norm_num)).trans
      (le_add_of_nonneg_right hnn))

/-- Average first over the new word. The square exceptions are paid on the
unconditional law of the square. -/
theorem step_sum_le (hr : 0 ≤ r) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (h : r + p + b = 1) (hz : 0 < z)
    (hs : prob r p b (fun x : Sample j j => ¬ full (mat x)) ≤ Real.exp (-(d * j)))
    (hm : prob r p b (fun x : Sample j j => modularBad r p b c x) ≤ Real.exp (-(e * j))) :
    (∑ x : Sample j j, weight r p b x *
      (∑ y : Word j, if missed z (mat x) (vector y) then colMass r p b y else 0)) ≤
      cost z c d e j := by
  let C := (j : ℝ) ^ 2 * max (16 / z) (Real.exp (-(c * j)))
  calc
    _ ≤ ∑ x : Sample j j, weight r p b x *
        ((if ¬ full (mat x) then (1 : ℝ) else 0) + (if modularBad r p b c x then 1 else 0) + C) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (missed_mass_all hr hp hb h hz x) (weight_nonneg hr hp hb x)
    _ = prob r p b (fun x : Sample j j => ¬ full (mat x)) +
        prob r p b (fun x : Sample j j => modularBad r p b c x) + C := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, weight_sum h, one_mul, prob_eq_sum]
      congr!
    _ ≤ _ := add_le_add (add_le_add hs hm) le_rfl

end FiniteMath.Boundary.Large
end
