module

public import Review.BallsRectangleProof.Rect
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # Two squares of forbidden cells sharing one line -/

noncomputable section
namespace BallsRect
open Finset
open scoped Classical

/-- Expectation under the binomial law. -/
def Ex (r : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (r + 1), (r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k) * f k

lemma Ex_add (r : ℕ) (p : ℝ) (f g : ℕ → ℝ) : Ex r p (fun k => f k + g k) = Ex r p f + Ex r p g := by
  unfold Ex; rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
lemma Ex_mul (r : ℕ) (p a : ℝ) (f : ℕ → ℝ) : Ex r p (fun k => a * f k) = a * Ex r p f := by
  unfold Ex; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring

lemma Ex_step (r : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    Ex (r + 1) p (fun k => k * f k) = (r + 1) * p * Ex r p (fun k => f (k + 1)) := by
  unfold Ex
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun k _ => ?_
  have : ((r + 1).choose (k + 1) : ℝ) * (k + 1) = (r + 1) * r.choose k := by
    exact_mod_cast (Nat.add_one_mul_choose_eq r k).symm
  rw [Nat.add_sub_add_right, pow_succ]
  push_cast
  linear_combination (p ^ k * p * (1 - p) ^ (r - k) * f (k + 1)) * this

lemma Ex0 (r : ℕ) (p : ℝ) : Ex r p (fun k => (k : ℝ) ^ 0) = 1 := by
  have := (add_pow p (1 - p) r).symm
  rw [add_sub_cancel, one_pow] at this
  exact (sum_congr rfl fun k _ => by ring).trans this

lemma Ex1 (r : ℕ) (p : ℝ) : Ex r p (fun k => (k : ℝ) ^ 1) = (1) * r ^ 1 * p ^ 1 := by
  rcases r with _ | r
  · simp [Ex]
  · have h := Ex_step r p (fun k => (k : ℝ) ^ 0)
    have e : (fun k : ℕ => (k : ℝ) * (k : ℝ) ^ 0) = fun k : ℕ => (k : ℝ) ^ 1 := by
      funext k; ring
    have e' : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 0) = fun k : ℕ => (1 : ℝ) * (k : ℝ) ^ 0 := by
      funext k; push_cast; ring
    rw [e] at h
    simp only [e'] at h
    simp only [h, Ex_mul, Ex0]
    push_cast; ring

lemma Ex2 (r : ℕ) (p : ℝ) : Ex r p (fun k => (k : ℝ) ^ 2) = (1) * r ^ 1 * p ^ 1 + (-1) * r ^ 1 * p ^ 2 + (1) * r ^ 2 * p ^ 2 := by
  rcases r with _ | r
  · simp [Ex]
  · have h := Ex_step r p (fun k => (k : ℝ) ^ 1)
    have e : (fun k : ℕ => (k : ℝ) * (k : ℝ) ^ 1) = fun k : ℕ => (k : ℝ) ^ 2 := by
      funext k; ring
    have e' : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 1) = fun k : ℕ => (1 : ℝ) * (k : ℝ) ^ 0 + (1 : ℝ) * (k : ℝ) ^ 1 := by
      funext k; push_cast; ring
    rw [e] at h
    simp only [e'] at h
    simp only [h, Ex_add, Ex_mul, Ex_mul, Ex0, Ex1]
    push_cast; ring

lemma Ex3 (r : ℕ) (p : ℝ) : Ex r p (fun k => (k : ℝ) ^ 3) = (1) * r ^ 1 * p ^ 1 + (-3) * r ^ 1 * p ^ 2 + (2) * r ^ 1 * p ^ 3 + (3) * r ^ 2 * p ^ 2 + (-3) * r ^ 2 * p ^ 3 + (1) * r ^ 3 * p ^ 3 := by
  rcases r with _ | r
  · simp [Ex]
  · have h := Ex_step r p (fun k => (k : ℝ) ^ 2)
    have e : (fun k : ℕ => (k : ℝ) * (k : ℝ) ^ 2) = fun k : ℕ => (k : ℝ) ^ 3 := by
      funext k; ring
    have e' : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2) = fun k : ℕ => (1 : ℝ) * (k : ℝ) ^ 0 + (2 : ℝ) * (k : ℝ) ^ 1 + (1 : ℝ) * (k : ℝ) ^ 2 := by
      funext k; push_cast; ring
    rw [e] at h
    simp only [e'] at h
    simp only [h, Ex_add, Ex_add, Ex_mul, Ex_mul, Ex_mul, Ex0, Ex1, Ex2]
    push_cast; ring

lemma Ex4 (r : ℕ) (p : ℝ) : Ex r p (fun k => (k : ℝ) ^ 4) = (1) * r ^ 1 * p ^ 1 + (-7) * r ^ 1 * p ^ 2 + (12) * r ^ 1 * p ^ 3 + (-6) * r ^ 1 * p ^ 4 + (7) * r ^ 2 * p ^ 2 + (-18) * r ^ 2 * p ^ 3 + (11) * r ^ 2 * p ^ 4 + (6) * r ^ 3 * p ^ 3 + (-6) * r ^ 3 * p ^ 4 + (1) * r ^ 4 * p ^ 4 := by
  rcases r with _ | r
  · simp [Ex]
  · have h := Ex_step r p (fun k => (k : ℝ) ^ 3)
    have e : (fun k : ℕ => (k : ℝ) * (k : ℝ) ^ 3) = fun k : ℕ => (k : ℝ) ^ 4 := by
      funext k; ring
    have e' : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 3) = fun k : ℕ => (1 : ℝ) * (k : ℝ) ^ 0 + (3 : ℝ) * (k : ℝ) ^ 1 + (3 : ℝ) * (k : ℝ) ^ 2 + (1 : ℝ) * (k : ℝ) ^ 3 := by
      funext k; push_cast; ring
    rw [e] at h
    simp only [e'] at h
    simp only [h, Ex_add, Ex_add, Ex_add, Ex_mul, Ex_mul, Ex_mul, Ex_mul, Ex0, Ex1, Ex2, Ex3]
    push_cast; ring

lemma Ex5 (r : ℕ) (p : ℝ) : Ex r p (fun k => (k : ℝ) ^ 5) = (1) * r ^ 1 * p ^ 1 + (-15) * r ^ 1 * p ^ 2 + (50) * r ^ 1 * p ^ 3 + (-60) * r ^ 1 * p ^ 4 + (24) * r ^ 1 * p ^ 5 + (15) * r ^ 2 * p ^ 2 + (-75) * r ^ 2 * p ^ 3 + (110) * r ^ 2 * p ^ 4 + (-50) * r ^ 2 * p ^ 5 + (25) * r ^ 3 * p ^ 3 + (-60) * r ^ 3 * p ^ 4 + (35) * r ^ 3 * p ^ 5 + (10) * r ^ 4 * p ^ 4 + (-10) * r ^ 4 * p ^ 5 + (1) * r ^ 5 * p ^ 5 := by
  rcases r with _ | r
  · simp [Ex]
  · have h := Ex_step r p (fun k => (k : ℝ) ^ 4)
    have e : (fun k : ℕ => (k : ℝ) * (k : ℝ) ^ 4) = fun k : ℕ => (k : ℝ) ^ 5 := by
      funext k; ring
    have e' : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 4) = fun k : ℕ => (1 : ℝ) * (k : ℝ) ^ 0 + (4 : ℝ) * (k : ℝ) ^ 1 + (6 : ℝ) * (k : ℝ) ^ 2 + (4 : ℝ) * (k : ℝ) ^ 3 + (1 : ℝ) * (k : ℝ) ^ 4 := by
      funext k; push_cast; ring
    rw [e] at h
    simp only [e'] at h
    simp only [h, Ex_add, Ex_add, Ex_add, Ex_add, Ex_mul, Ex_mul, Ex_mul, Ex_mul, Ex_mul, Ex0, Ex1, Ex2, Ex3, Ex4]
    push_cast; ring

lemma Ex6 (r : ℕ) (p : ℝ) : Ex r p (fun k => (k : ℝ) ^ 6) = (1) * r ^ 1 * p ^ 1 + (-31) * r ^ 1 * p ^ 2 + (180) * r ^ 1 * p ^ 3 + (-390) * r ^ 1 * p ^ 4 + (360) * r ^ 1 * p ^ 5 + (-120) * r ^ 1 * p ^ 6 + (31) * r ^ 2 * p ^ 2 + (-270) * r ^ 2 * p ^ 3 + (715) * r ^ 2 * p ^ 4 + (-750) * r ^ 2 * p ^ 5 + (274) * r ^ 2 * p ^ 6 + (90) * r ^ 3 * p ^ 3 + (-390) * r ^ 3 * p ^ 4 + (525) * r ^ 3 * p ^ 5 + (-225) * r ^ 3 * p ^ 6 + (65) * r ^ 4 * p ^ 4 + (-150) * r ^ 4 * p ^ 5 + (85) * r ^ 4 * p ^ 6 + (15) * r ^ 5 * p ^ 5 + (-15) * r ^ 5 * p ^ 6 + (1) * r ^ 6 * p ^ 6 := by
  rcases r with _ | r
  · simp [Ex]
  · have h := Ex_step r p (fun k => (k : ℝ) ^ 5)
    have e : (fun k : ℕ => (k : ℝ) * (k : ℝ) ^ 5) = fun k : ℕ => (k : ℝ) ^ 6 := by
      funext k; ring
    have e' : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 5) = fun k : ℕ => (1 : ℝ) * (k : ℝ) ^ 0 + (5 : ℝ) * (k : ℝ) ^ 1 + (10 : ℝ) * (k : ℝ) ^ 2 + (10 : ℝ) * (k : ℝ) ^ 3 + (5 : ℝ) * (k : ℝ) ^ 4 + (1 : ℝ) * (k : ℝ) ^ 5 := by
      funext k; push_cast; ring
    rw [e] at h
    simp only [e'] at h
    simp only [h, Ex_add, Ex_add, Ex_add, Ex_add, Ex_add, Ex_mul, Ex_mul, Ex_mul, Ex_mul, Ex_mul, Ex_mul, Ex0, Ex1, Ex2, Ex3, Ex4, Ex5]
    push_cast; ring

/-- The sixth moment of 1 + D. -/
lemma E6 (r : ℕ) : Ex r (1 / 4) (fun k => (1 + (k : ℝ)) ^ 6) =
    Ex r (1 / 4) (fun k => (1 : ℝ) * (k : ℝ) ^ 0 + (6 : ℝ) * (k : ℝ) ^ 1 + (15 : ℝ) * (k : ℝ) ^ 2 + (20 : ℝ) * (k : ℝ) ^ 3 + (15 : ℝ) * (k : ℝ) ^ 4 + (6 : ℝ) * (k : ℝ) ^ 5 + (1 : ℝ) * (k : ℝ) ^ 6) := by
  congr 1; funext k; ring

/-- f_r of the proof. -/
def f (r : ℕ) : ℝ :=
  (2 * r ^ 4 + 57 * r ^ 3 + 402 * r ^ 2 + 883 * r + 512) / (512 * (r + 1) ^ 4)

lemma z_six (r : ℕ) : 8192 * ((r : ℝ) + 1) ^ 6 * (z r 6 - f r) =
    r * (6775 + 13031 * r + 1305 * r ^ 2 - 1937 * r ^ 3 - 712 * r ^ 4 - 30 * r ^ 5) := by
  have h : ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) *
      ((1 + k) / (r + 1)) ^ 6 = Ex r (1 / 4) (fun k => (1 + (k : ℝ)) ^ 6) / ((r : ℝ) + 1) ^ 6 := by
    unfold Ex
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [div_pow (1 + (k : ℝ)), show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, mul_div_assoc]
  unfold z
  rw [h, E6]
  simp only [Ex_add, Ex_mul, Ex0, Ex1, Ex2, Ex3, Ex4, Ex5, Ex6]
  unfold f
  field_simp
  ring

/-- Fourth place: z₆ is larger up to radius two and f_r from radius three on. -/
theorem order_six (r : ℕ) (hr : 1 ≤ r) : (r ≤ 2 → f r < z r 6) ∧ (3 ≤ r → z r 6 < f r) := by
  have h := z_six r
  have hp : (0 : ℝ) < 8192 * ((r : ℝ) + 1) ^ 6 := by positivity
  constructor
  · intro h2
    have : 0 < 8192 * ((r : ℝ) + 1) ^ 6 * (z r 6 - f r) := by
      rw [h]; interval_cases r <;> norm_num
    exact sub_pos.mp (pos_of_mul_pos_right this hp.le)
  · intro h3
    have h3' : (3 : ℝ) ≤ r := by exact_mod_cast h3
    have : 8192 * ((r : ℝ) + 1) ^ 6 * (z r 6 - f r) < 0 := by
      rw [h]
      obtain ⟨x, hx⟩ : ∃ x : ℝ, (r : ℝ) = 3 + x := ⟨r - 3, by ring⟩
      have x0 : 0 ≤ x := by linarith
      rw [hx]
      refine mul_neg_of_pos_of_neg (by linarith) ?_
      have e : 6775 + 13031 * (3 + x) + 1305 * (3 + x) ^ 2 - 1937 * (3 + x) ^ 3 -
          712 * (3 + x) ^ 4 - 30 * (3 + x) ^ 5 = -(59648 * x ^ 0 + 120484 * x ^ 1 + 62676 * x ^ 2 + 13181 * x ^ 3 + 1162 * x ^ 4 + 30 * x ^ 5) := by ring
      rw [e, neg_lt_zero]; positivity
    exact sub_neg.mp (neg_of_mul_neg_right this hp.le)

end BallsRect
