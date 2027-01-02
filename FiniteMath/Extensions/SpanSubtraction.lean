module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
The triangular subtraction in Paper 1, for any finite list.
An edge may skip levels. Only the height and the number of possible
larger spaces per smaller one enter the loss.
-/

namespace SpanSubtraction

open Finset

noncomputable section

variable {I : Type*} [Fintype I]

def propagated (smaller : I → Finset I) (x : I → ℝ) (i : I) : ℝ :=
  ∑ j ∈ smaller i, x j

/-- The number of larger members can be bounded using the actual
containment relation, independently of how many smaller members each has. -/
def fanout (smaller : I → Finset I) (j : I) : ℝ := by
  classical
  exact ∑ i : I, if j ∈ smaller i then (1 : ℝ) else 0

theorem mass (smaller : I → Finset I) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (M : ℝ) (hm : ∀ j, fanout smaller j ≤ M) :
    ∑ i, propagated smaller x i ≤ M * ∑ j, x j := by
  classical
  calc
    _ = ∑ i : I, ∑ j : I, if j ∈ smaller i then x j else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [propagated]
    _ = ∑ j, fanout smaller j * x j := by
      rw [sum_comm]
      simp only [fanout, sum_mul, ite_mul, one_mul, zero_mul]
    _ ≤ ∑ j, M * x j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hm j) (hx j)
    _ = _ := (mul_sum _ _ _).symm

def below (level : I → ℕ) (h : ℕ) (x : I → ℝ) (i : I) : ℝ :=
  if level i < h then |x i| else 0

def growth (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | h + 1 => 1 + M * growth M h

theorem layered (smaller : I → Finset I) (level : I → ℕ)
    (hlevel : ∀ i, ∀ j ∈ smaller i, level j < level i)
    (x y : I → ℝ) (recurrence : ∀ i, x i = y i - propagated smaller x i)
    (M : ℝ) (hM : 0 ≤ M) (hm : ∀ j, fanout smaller j ≤ M) (h : ℕ) :
    ∑ i, below level h x i ≤ growth M h * ∑ i, |y i| := by
  classical
  induction h with
  | zero => simp [below, growth]
  | succ h ih =>
    have hp : ∀ i, 0 ≤ below level h x i := by
      intro i
      unfold below
      split
      · exact abs_nonneg _
      · exact le_rfl
    have step (i : I) : below level (h+1) x i ≤
        |y i| + propagated smaller (below level h x) i := by
      unfold below
      split
      next hi =>
        rw [recurrence i]
        apply (abs_sub _ _).trans
        apply add_le_add_right
        unfold propagated
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro j hj
        have hl := hlevel i j hj
        simp [show level j < h by omega]
      next =>
        exact add_nonneg (abs_nonneg _) (sum_nonneg fun j _ => hp j)
    apply (sum_le_sum (fun i _ => step i)).trans
    rw [sum_add_distrib, growth, add_mul, one_mul, mul_assoc]
    exact add_le_add_right ((mass smaller _ hp M hm).trans (mul_le_mul_of_nonneg_left ih hM)) _

/-- The equation for the raw weights uses the true span probabilities
plus an omitted mass. The computed sum at every retained level has an
absolute error bounded independently of the total number of list members. -/
theorem absolute_error (smaller : I → Finset I) (level : I → ℕ)
    (hlevel : ∀ i, ∀ j ∈ smaller i, level j < level i)
    (h : ℕ) (height : ∀ i, level i < h)
    (raw exactMass computed omitted : I → ℝ)
    (raw_eq : ∀ i, raw i = exactMass i + propagated smaller exactMass i + omitted i)
    (subtraction : ∀ i, computed i = raw i - propagated smaller computed i)
    (M : ℝ) (hM : 0 ≤ M) (hm : ∀ j, fanout smaller j ≤ M) :
    ∑ i, |computed i - exactMass i| ≤ growth M h * ∑ i, |omitted i| := by
  let x (i : I) := computed i - exactMass i
  have recEq (i : I) : x i = omitted i - propagated smaller x i := by
    dsimp [propagated, x]
    rw [sum_sub_distrib]
    have it := subtraction i
    rw [raw_eq i] at it
    unfold propagated at it
    linarith
  simpa only [below, ite_eq_left (height _), x] using
    layered smaller level hlevel x omitted recEq M hM hm h

end

end SpanSubtraction
