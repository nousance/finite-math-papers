module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
An exact identity for an arbitrary finite family of unit vectors over ℝ.
For the clique coordinates of the weighted graph, the left side of
`identity` is twice the excess over the balanced lower bound on nonedges.
The final term counts ordered pairs, including the diagonal.
-/

namespace FrameIdentity

open Finset

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

def gram (x : I → A → ℝ) (i j : I) : ℝ := ∑ a, x i a * x j a

def moment (x : I → A → ℝ) (a b : A) : ℝ := ∑ i, x i a * x i b

private theorem expand (f g : A → ℝ) :
    (∑ a, f a * g a) ^ 2 = ∑ a, ∑ b, f a * g a * (f b * g b) := by
  rw [sq, sum_mul]
  exact sum_congr rfl fun a _ => mul_sum _ _ _

private theorem exchange (f : A → A → I → I → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem energy (x : I → A → ℝ) :
    (∑ a, ∑ b, moment x a b ^ 2) = ∑ i, ∑ j, gram x i j ^ 2 := by
  simp_rw [moment, gram, expand]
  rw [exchange]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem trace (x : I → A → ℝ) (unit : ∀ i, ∑ a, x i a ^ 2 = 1) :
    ∑ a, moment x a a = (Fintype.card I : ℝ) := by
  simp_rw [moment, ← sq]
  rw [sum_comm]
  simp [unit]

variable [DecidableEq A]

def deviation (x : I → A → ℝ) (L : ℝ) : ℝ :=
  ∑ a, ∑ b, (moment x a b - if a = b then L else 0) ^ 2

theorem centred (x : I → A → ℝ) (L : ℝ) (unit : ∀ i, ∑ a, x i a ^ 2 = 1)
    (mean : (Fintype.card A : ℝ) * L = Fintype.card I) :
    deviation x L = (∑ i, ∑ j, gram x i j ^ 2) - L * Fintype.card I := by
  have row (a : A) :
      (∑ b, (moment x a b - if a = b then L else 0) ^ 2)
        = (∑ b, moment x a b ^ 2) + (L ^ 2 - 2 * L * moment x a a) := by
    have term (b : A) :
        (moment x a b - if a = b then L else 0) ^ 2 = moment x a b ^ 2 +
          (if a = b then L ^ 2 - 2 * L * moment x a a else 0) := by
      by_cases h : a = b
      · subst b
        simp only [ite_true]
        ring
      · simp [h]
    simp [term, sum_add_distrib]
  simp_rw [deviation, row]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      card_univ, ← mul_sum, trace x unit, energy x]
  linarith only [congrArg (fun z : ℝ => z * L) mean]

def nonorthogonal (z : ℝ) : ℝ := if z = 0 then 0 else 1

def defect (z : ℝ) : ℝ := if z = 0 then 0 else 1 - z ^ 2

theorem identity (x : I → A → ℝ) (L : ℝ) (unit : ∀ i, ∑ a, x i a ^ 2 = 1)
    (mean : (Fintype.card A : ℝ) * L = Fintype.card I) :
    (∑ i, ∑ j, nonorthogonal (gram x i j)) - L * Fintype.card I =
      deviation x L + ∑ i, ∑ j, defect (gram x i j) := by
  have split (z : ℝ) : defect z = nonorthogonal z - z ^ 2 := by
    by_cases h : z = 0 <;> simp [defect, nonorthogonal, h]
  simp_rw [centred x L unit mean, split, sum_sub_distrib]
  ring

/-- The squared error of the projection sum in *any* unit direction
is at most the squared deviation of the second moment. -/
theorem projection (x : I → A → ℝ) (L : ℝ) (z : A → ℝ)
    (unit : ∑ a, z a ^ 2 = 1) :
    ((∑ i, (∑ a, x i a * z a) ^ 2) - L) ^ 2 ≤ deviation x L := by
  let D (a b : A) := moment x a b - if a = b then L else 0
  let y (a : A) := ∑ b, D a b * z b
  have row (a : A) : y a ^ 2 ≤ ∑ b, D a b ^ 2 := by
    simpa only [unit, mul_one] using sum_mul_sq_le_sq_mul_sq univ (D a) z
  have proj (a : A) :
      y a = (∑ i, x i a * (∑ b, x i b * z b)) - L * z a := by
    simp only [y, D, sub_mul, sum_sub_distrib, moment, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
    simp
  have eq : ∑ a, y a * z a = (∑ i, (∑ a, x i a * z a) ^ 2) - L := by
    have term (a : A) :
        y a * z a = (∑ i, x i a * z a * (∑ b, x i b * z b)) - L * z a ^ 2 := by
      rw [proj, sub_mul, sum_mul]
      simp [sq, mul_assoc, mul_left_comm, mul_comm]
    simp_rw [term]
    rw [sum_sub_distrib, ← mul_sum, unit, mul_one, sum_comm]
    simp_rw [← sum_mul, sq]
  rw [← eq]
  have bound := sum_mul_sq_le_sq_mul_sq univ y z
  rw [unit, mul_one] at bound
  exact bound.trans (sum_le_sum fun a _ => row a)

end

end FrameIdentity
