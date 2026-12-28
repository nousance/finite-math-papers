module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Sums over the levels of the design
-/

noncomputable section
open Finset
namespace LostBudget

theorem below_one {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (n : ℕ) : (1-q)^n * (1+q)^n ≤ 1 := by
  rw [← mul_pow]
  exact pow_le_one₀ (by nlinarith) (by nlinarith)

theorem absent {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) {n : ℕ} (hn : 1 ≤ n) : q*(1-q)^n ≤ 1/n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have p0 : 0 ≤ (1-q)^n := pow_nonneg (by linarith) _
  have b := one_add_mul_le_pow (a := q) (by linarith) n
  have := (mul_le_mul_of_nonneg_left b p0).trans (below_one q0 q1 n)
  rw [le_div_iff₀ n0]
  nlinarith

theorem quad {q : ℝ} (q0 : 0 ≤ q) (n : ℕ) : 1 + n*q + n*(n-1)/2*q^2 ≤ (1+q)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+q)
    refine le_trans ?_ this
    have n1 : 0 ≤ (n:ℝ)*(n-1) := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp
      · have : (1:ℝ) ≤ n := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ (n:ℝ)*(n-1)*q^3 := mul_nonneg n1 (by positivity)
    push_cast
    nlinarith

theorem absent_sq {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) {n : ℕ} (hn : 1 ≤ n) : q^2*(1-q)^n ≤ 4/n^2 := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have p0 : 0 ≤ (1-q)^n := pow_nonneg (by linarith) _
  have p1 : (1-q)^n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [le_div_iff₀ (by positivity)]
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have : q^2 ≤ 1 := pow_le_one₀ q0 q1
    have := mul_le_mul this p1 p0 zero_le_one
    norm_num at this ⊢
    linarith
  · have n2 : (2:ℝ) ≤ n := by exact_mod_cast h
    have b := (mul_le_mul_of_nonneg_left (quad q0 n) p0).trans (below_one q0 q1 n)
    have c : (n:ℝ)^2*q^2 ≤ 4*(1 + n*q + n*(n-1)/2*q^2) := by
      have : 0 ≤ (n:ℝ)*q := by positivity
      have : 0 ≤ (n*(n-2))*q^2 := mul_nonneg (mul_nonneg n0.le (by linarith)) (sq_nonneg q)
      nlinarith
    have := mul_le_mul_of_nonneg_left c p0
    nlinarith

theorem budget (J : ℕ) : ∑ l : Fin (J+1), 3^(l:ℕ) * 4^(J-l) ≤ 4*4^J := by
  have h : ∀ J : ℕ, ∑ l ∈ range (J+1), 3^l * 4^(J-l) + 3^(J+1) = 4^(J+1) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ]
      have : ∑ l ∈ range (J+1), 3^l * 4^(J+1-l) = 4*∑ l ∈ range (J+1), 3^l * 4^(J-l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have := Finset.mem_range.mp hl
        rw [show J+1-l = (J-l)+1 by omega, pow_succ]; ring
      rw [this, Nat.sub_self, pow_zero, mul_one]
      have e1 : 3^(J+1+1) = 3*3^(J+1) := by ring
      have e2 : 4^(J+1+1) = 4*4^(J+1) := by ring
      omega
  have := h J
  rw [Fin.sum_univ_eq_sum_range (fun l => 3^l * 4^(J-l)) (J+1)]
  have e2 : 4^(J+1) = 4*4^J := by ring
  rw [e2] at this
  exact Nat.le.intro this

theorem geometric {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) (n : ℕ) : ∑ l ∈ range n, x^l ≤ 1/(1-x) := by
  rw [le_div_iff₀ (by linarith)]
  have := geom_sum_mul_neg x n
  rw [this]
  linarith [pow_nonneg x0 n]

theorem weighted (n : ℕ) : ∑ l ∈ range n, (l:ℝ)*(2/3)^l ≤ 6 := by
  have h : ∀ n : ℕ, ∑ l ∈ range n, (l:ℝ)*(2/3)^l = 6 - (3*n+6)*(2/3)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  rw [h]
  have : (0:ℝ) ≤ (3*n+6)*(2/3)^n := by positivity
  linarith

theorem six_eight (l : ℕ) : (6:ℝ)^l * Real.exp (-(3*l)) ≤ (3/4)^l := by
  have e : Real.exp (-(3*(l:ℝ))) = (Real.exp (-1))^(3*l) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have b : Real.exp (-1) ≤ 1/2 := by
    have := Real.add_one_le_exp (1:ℝ)
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [e, pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ l
  have : Real.exp (-1)^3 ≤ (1/2)^3 := pow_le_pow_left₀ (Real.exp_pos _).le b 3
  linarith

end LostBudget
