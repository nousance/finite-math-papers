module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-! # Counting the 3 by 4 sign arrays by the number of signed pairs of rows -/

namespace FiniteMath.Boundary.Expansion.SuppMore.Example

open Finset

abbrev Line := Fin 4 → Bool

/-- 1 if the two lines agree up to one sign, and 0 otherwise. -/
def tie (a b : Line) : ℕ := if (∀ j, a j = b j) ∨ ∀ j, a j = !b j then 1 else 0

/-- The number of pairs of rows which agree up to one sign. -/
def ties (y : Fin 3 → Line) : ℕ := tie (y 0) (y 1) + tie (y 0) (y 2) + tie (y 1) (y 2)

def add (a c : Line) : Line := fun j => a j ^^ c j

theorem add_add (a c : Line) : add (add a c) c = a := by
  funext j
  simp [add]

theorem tie_add (a b c : Line) : tie (add a c) (add b c) = tie a b := by
  unfold tie add
  congr 1
  refine propext (or_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)) <;>
    cases a j <;> cases b j <;> cases c j <;> simp

theorem tie_add_left (a c : Line) : tie a c = tie (add a c) fun _ => false := by
  rw [← tie_add a c c]
  congr 1
  funext j
  simp [add]

/-- Every function of the number of ties is summed over two lines only. -/
theorem sum_ties (g : ℕ → ℝ) : ∑ y : Fin 3 → Line, g (ties y) =
    16 * ∑ a : Line, ∑ b : Line, g (tie a b + tie a (fun _ => false) + tie b fun _ => false) := by
  let e : (Fin 3 → Line) ≃ Line × Line × Line :=
    ⟨fun y => (y 2, y 0, y 1), fun p => ![p.2.1, p.2.2, p.1], fun y => by
      funext i; fin_cases i <;> rfl, fun p => rfl⟩
  rw [Fintype.sum_equiv e (fun y => g (ties y))
    (fun p => g (tie p.2.1 p.2.2 + tie p.2.1 p.1 + tie p.2.2 p.1)) fun y => rfl,
    Fintype.sum_prod_type]
  have h : ∀ c : Line, ∑ p : Line × Line, g (tie p.1 p.2 + tie p.1 c + tie p.2 c) =
      ∑ a : Line, ∑ b : Line, g (tie a b + tie a (fun _ => false) + tie b fun _ => false) := by
    intro c
    let s : Line ≃ Line := ⟨fun a => add a c, fun a => add a c, fun a => add_add a c, fun a => add_add a c⟩
    rw [← Fintype.sum_prod_type' (f := fun a b : Line =>
      g (tie a b + tie a (fun _ => false) + tie b fun _ => false))]
    refine Fintype.sum_equiv (s.prodCongr s) _ _ fun p => ?_
    change _ = g (tie (add p.1 c) (add p.2 c) + tie (add p.1 c) (fun _ => false) +
      tie (add p.2 c) fun _ => false)
    rw [tie_add, ← tie_add_left, ← tie_add_left]
  rw [sum_congr rfl fun c _ => h c, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem table : ((univ : Finset (Line × Line)).filter fun p =>
      tie p.1 p.2 + tie p.1 (fun _ => false) + tie p.2 (fun _ => false) = 1).card = 84 ∧
    ((univ : Finset (Line × Line)).filter fun p =>
      tie p.1 p.2 + tie p.1 (fun _ => false) + tie p.2 (fun _ => false) = 3).card = 4 ∧
    ((univ : Finset (Line × Line)).filter fun p =>
      tie p.1 p.2 + tie p.1 (fun _ => false) + tie p.2 (fun _ => false) = 0).card = 168 := by
  decide +kernel

theorem values : ∀ p : Line × Line, tie p.1 p.2 + tie p.1 (fun _ => false) + tie p.2 (fun _ => false) = 0 ∨
    tie p.1 p.2 + tie p.1 (fun _ => false) + tie p.2 (fun _ => false) = 1 ∨
    tie p.1 p.2 + tie p.1 (fun _ => false) + tie p.2 (fun _ => false) = 3 := by
  decide +kernel

/-- Of the 4096 arrays, 2688 have no tie, 1344 have one and 64 have three. -/
theorem sum_values (g : ℕ → ℝ) :
    ∑ y : Fin 3 → Line, g (ties y) = 2688 * g 0 + 1344 * g 1 + 64 * g 3 := by
  rw [sum_ties, ← Fintype.sum_prod_type' (f := fun a b : Line =>
      g (tie a b + tie a (fun _ => false) + tie b fun _ => false))]
  have h : ∀ p : Line × Line, g (tie p.1 p.2 + tie p.1 (fun _ => false) + tie p.2 fun _ => false) =
      (if tie p.1 p.2 + tie p.1 (fun _ => false) + tie p.2 (fun _ => false) = 0 then g 0 else 0) +
      (if tie p.1 p.2 + tie p.1 (fun _ => false) + tie p.2 (fun _ => false) = 1 then g 1 else 0) +
      (if tie p.1 p.2 + tie p.1 (fun _ => false) + tie p.2 (fun _ => false) = 3 then g 3 else 0) := by
    intro p
    rcases values p with h | h | h <;> rw [h] <;> simp
  obtain ⟨h1, h3, h0⟩ := table
  rw [sum_congr rfl fun p _ => h p, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    ← sum_filter, sum_const, sum_const, sum_const, h0, h1, h3]
  simp only [nsmul_eq_mul]
  push_cast
  ring

end FiniteMath.Boundary.Expansion.SuppMore.Example
