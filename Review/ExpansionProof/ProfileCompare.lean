module

public import Review.ExpansionProof.ProfileScale

@[expose] public section

/-! # Locations of the three changes

The first two comparisons use entire families. For the third comparison
any two different degrees in the last family suffice. A change of the
largest monomial at log n is included in the second comparison.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Profile

open Finset Real Filter Topology Asymptotics

variable {P : ℕ → ℕ → ℝ} {d s t n : ℕ} {l : ℕ → ℝ}

private theorem theta_term {F G : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ n, 0 < n → F n = a * G n) : F =Θ[atTop] G :=
  Filter.EventuallyEq.trans_isTheta ((eventually_gt_atTop 0).mono h)
    ((isTheta_refl G atTop).const_mul_left ha.ne')

theorem large_theta (hd : 2 ≤ d) (l : ℕ → ℝ) :
    (fun n => large d n (l n)) =Θ[atTop] fun n => exp (exponent (2*d+4) 0 n (l n)) :=
  theta_term (L_pos hd) fun n hn => large_exp d hn (l n)

theorem middle_theta (d : ℕ) (l : ℕ → ℝ) :
    (fun n => middle d n (l n)) =Θ[atTop] fun n => exp (exponent (2*d+3) (3/2) n (l n)) :=
  theta_term (U_pos d) fun n hn => middle_exp d hn (l n)

theorem piece_theta (hp : 0 < P d s) (l : ℕ → ℝ) :
    (fun n => piece P d s n (l n)) =Θ[atTop] fun n => exp (exponent s 2 n (l n)) :=
  theta_term hp fun n hn => piece_exp P d s hn (l n)

/-- A degree maximizing the power of x before applying the coefficients. -/
def degree (d n : ℕ) (u : ℝ) : ℕ := if u ≤ log n then 2*d+2 else d+2

theorem degree_mem (d n : ℕ) (u : ℝ) : degree d n u ∈ sizes d := by
  unfold degree
  split
  · exact top_mem d
  · exact bottom_mem d

theorem exponent_le (hs : s ∈ sizes d) (n : ℕ) (u : ℝ) :
    exponent s 2 n u ≤ exponent (degree d n u) 2 n u := by
  unfold exponent degree
  apply add_le_add_left
  split
  · rename_i hu
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_sizes.mp hs).2) (sub_nonneg.mpr hu)
  · rename_i hu
    exact mul_le_mul_of_nonpos_right (Nat.cast_le.mpr (mem_sizes.mp hs).1)
      (sub_nonpos.mpr (le_of_not_ge hu))

theorem last_theta (hp : ∀ s ∈ sizes d, 0 < P d s) (l : ℕ → ℝ) :
    (fun n => last P d n (l n)) =Θ[atTop]
      fun n => exp (exponent (degree d n (l n)) 2 n (l n)) := by
  refine theta_of_sandwich (b := ∑ s ∈ sizes d, P d s)
    (lt_min (hp _ (top_mem d)) (hp _ (bottom_mem d))) (.of_forall fun _ => (exp_pos _).le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [last_eq_sum]
  constructor
  · have hmin : min (P d (2*d+2)) (P d (d+2)) ≤ P d (degree d n (l n)) := by
      unfold degree
      split
      · exact min_le_left _ _
      · exact min_le_right _ _
    refine (mul_le_mul_of_nonneg_right hmin (exp_pos _).le).trans ?_
    rw [← piece_exp _ _ _ hn]
    exact single_le_sum (fun s hs => (piece_pos (hp s hs) hn (l n)).le) (degree_mem d n (l n))
  · rw [sum_mul]
    refine sum_le_sum fun s hs => ?_
    rw [piece_exp _ _ _ hn]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (exponent_le hs _ _)) (hp s hs).le

theorem first_window (hd : 2 ≤ d) (l : ℕ → ℝ) :
    Window (fun n => large d n (l n)) (fun n => middle d n (l n)) (offset (2/5) l) := by
  refine Window.congr ?_ (large_theta hd l) (middle_theta d l)
  apply exp_window_linear (by norm_num : 0 < (5/2:ℝ))
  intro n
  unfold exponent offset
  push_cast
  ring

/-- For x ≥ 1 the log ratio differs from the linear comparison by a
bounded coefficient term. When x falls below one the last family gets
an additional d times the positive part of the offset from log n. -/
theorem second_window (hp : ∀ s ∈ sizes d, 0 < P d s) (l : ℕ → ℝ) :
    Window (fun n => middle d n (l n)) (fun n => last P d n (l n)) (offset (2/3) l) := by
  refine Window.congr ?_ (middle_theta d l) (last_theta hp l)
  apply exp_window (by norm_num : 0 < (3/2:ℝ)) (Nat.cast_nonneg d)
  intro n
  have hn := log_natCast_nonneg n
  have hd := Nat.cast_nonneg (α := ℝ) d
  unfold exponent degree offset
  split
  · push_cast
    constructor
    · exact le_of_eq (by ring)
    · linarith [mul_nonneg hd (le_max_left 0 (l n - 2/3 * log n))]
  · rename_i hu
    rw [max_eq_right (by linarith : 0 ≤ l n - 2/3 * log n)]
    push_cast
    constructor
    · linarith [mul_nonneg hd (sub_nonneg.mpr (le_of_not_ge hu))]
    · linarith [mul_nonneg hd hn]

/-- All pairs of active sizes, including adjacent sizes, have exactly
the same bounded-width comparability window. -/
theorem degree_window (hs : 0 < P d s) (ht : 0 < P d t) (hst : s < t) (l : ℕ → ℝ) :
    Window (fun n => piece P d t n (l n)) (fun n => piece P d s n (l n))
      (fun n : ℕ => l n - log n) := by
  refine Window.congr ?_ (piece_theta ht l) (piece_theta hs l)
  apply exp_window_linear (sub_pos.mpr (Nat.cast_lt.mpr hst : (s:ℝ) < t))
  intro n
  unfold exponent
  ring

end FiniteMath.Boundary.Expansion.Profile
end
