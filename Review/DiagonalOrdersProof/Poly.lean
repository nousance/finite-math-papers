module

public import Review.DiagonalOrdersProof.Weight
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! # H_i is a polynomial of degree at most 2 i -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalOrders
open Finset Polynomial

/-- Sums of powers are polynomials. -/
theorem sum_pow (d : ℕ) : ∃ q : ℝ[X], q.natDegree ≤ d + 1 ∧ ∀ k : ℕ, q.eval (k : ℝ) = ∑ t ∈ range k, (t : ℝ) ^ d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    choose! q hq1 hq2 using ih
    refine ⟨C ((d : ℝ) + 1)⁻¹ * (X ^ (d + 1) - ∑ a ∈ range d, C ((d + 1).choose a : ℝ) * q a), ?_, fun k => ?_⟩
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) ?_))
      refine natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
      have := mem_range.mp ha
      exact (natDegree_C_mul_le _ _).trans ((hq1 a this).trans (by omega))
    · have h1 : (k : ℝ) ^ (d + 1) = ∑ a ∈ range d, ((d + 1).choose a : ℝ) * (∑ t ∈ range k, (t : ℝ) ^ a) + (d + 1) * ∑ t ∈ range k, (t : ℝ) ^ d := by
        induction k with
        | zero => simp
        | succ k ihk =>
          have h2 : ((k : ℝ) + 1) ^ (d + 1) = (k : ℝ) ^ (d + 1) + ∑ a ∈ range d, ((d + 1).choose a : ℝ) * (k : ℝ) ^ a + (d + 1) * (k : ℝ) ^ d := by
            rw [add_pow, sum_range_succ, sum_range_succ]
            simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, Nat.choose_succ_self_right]
            rw [sum_congr rfl fun a _ => mul_comm ((k : ℝ) ^ a) _]
            push_cast; ring
          push_cast
          rw [h2, ihk, sum_range_succ (fun t : ℕ => (t : ℝ) ^ d)]
          simp only [sum_range_succ, mul_add, sum_add_distrib]
          ring
      rw [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_finsetSum, h1]
      have h3 : ∑ a ∈ range d, eval (k : ℝ) (C ((d + 1).choose a : ℝ) * q a) = ∑ a ∈ range d, ((d + 1).choose a : ℝ) * (∑ t ∈ range k, (t : ℝ) ^ a) := by
        refine sum_congr rfl fun a ha => ?_
        rw [eval_mul, eval_C, hq2 a (mem_range.mp ha)]
      rw [h3, add_sub_cancel_left]
      have : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp

theorem sum_poly (p : ℝ[X]) (d : ℕ) (hp : p.natDegree ≤ d) : ∃ q : ℝ[X], q.natDegree ≤ d + 1 ∧ ∀ k : ℕ, q.eval (k : ℝ) = ∑ t ∈ range k, p.eval (t : ℝ) := by
  choose q hq1 hq2 using sum_pow
  refine ⟨∑ a ∈ range (d + 1), C (p.coeff a) * q a, natDegree_sum_le_of_forall_le _ _ fun a ha => ?_, fun k => ?_⟩
  · have := mem_range.mp ha
    exact (natDegree_C_mul_le _ _).trans ((hq1 a).trans (by omega))
  · rw [eval_finsetSum]
    simp only [eval_mul, eval_C, hq2, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [eval_eq_sum_range' (n := d + 1) (by omega)]

theorem exists_H (i : ℕ) : ∃ q : ℝ[X], q.natDegree ≤ 2 * i ∧ ∀ k : ℕ, q.eval (k : ℝ) = hs i k := by
  induction i with
  | zero => exact ⟨1, by simp, fun k => by rw [hs_zero]; simp⟩
  | succ i ih =>
    obtain ⟨p, hp1, hp2⟩ := ih
    obtain ⟨q, hq1, hq2⟩ := sum_poly (X * p.comp (X + 1)) (2 * i + 1) (by
      refine natDegree_mul_le.trans ?_
      have h1 := natDegree_comp_le (p := p) (q := (X + 1 : ℝ[X]))
      have h2 : (X + 1 : ℝ[X]).natDegree ≤ 1 := by
        have := natDegree_X_add_C (1 : ℝ)
        rw [C_1] at this; exact this.le
      have h3 : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
      nlinarith)
    refine ⟨q, by omega, fun k => ?_⟩
    rw [hq2]
    induction k with
    | zero => simp [hs_none]
    | succ k ihk =>
      rw [sum_range_succ, ihk, hs_succ, ← hp2]; simp

theorem unique_H {p q : ℝ[X]} (h : ∀ k : ℕ, p.eval (k : ℝ) = q.eval (k : ℝ)) : p = q := by
  refine Polynomial.eq_of_infinite_eval_eq p q ?_
  refine Set.Infinite.mono (s := Set.range fun k : ℕ => (k : ℝ)) ?_ (Set.infinite_range_of_injective Nat.cast_injective)
  rintro _ ⟨k, rfl⟩; exact h k

end DiagonalOrders
