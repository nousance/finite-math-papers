module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # One entry at a time

The companion to Paper 11 on prescribed off-diagonal entries, the table of Section 5.1. There are
two positions with label fields of orders 7 and 2, three summands and the symmetric rule. The
points 0 and 1 are reserved for the plus and minus tests of the first summand, 2 and 3 for the
second, 4 and 5 for the third. -/

noncomputable section
namespace FiniteMath.Verification.SymmTextTable
open Finset

/-- The distinguished letter. -/
def a : ℝ := (1 + 2 * √2) / 4

/-- The label `(u, v)` is the affine function `z ↦ u + v z`. -/
abbrev Label (q : ℕ) := ZMod q × ZMod q

def eval {q : ℕ} (f : Label q) (z : ZMod q) : ZMod q := f.1 + f.2 * z

abbrev Word := Label 7 × Label 2

/-- The three summands: one copy of `1 - a` and two copies of `√2 - a`. All their signs are plus. -/
def lam : Fin 3 → ℝ := ![1 - a, √2 - a, √2 - a]

/-- The points reserved at the first position for the plus and the minus test of a summand. -/
def plus : Fin 3 → ZMod 7 := ![0, 2, 4]

def minus : Fin 3 → ZMod 7 := ![1, 3, 5]

/-- The symmetric sign `s_i`: one if the labels differ. -/
def sgn {q : ℕ} (f g : Label q) : ℤ := if f = g then 0 else 1

/-- The initial bits `P` and `N` at a position. -/
def start {q : ℕ} (f g : Label q) : ℤ × ℤ :=
  (if sgn f g = 1 then 1 else 0, if sgn f g = -1 then 1 else 0)

/-- The update of `(P, N)` at the first position. Here `D` is the indicator of a disagreement at
the second position. -/
def update (j : Fin 3) (f g : Label 7) (D : ℤ) (b : ℤ × ℤ) : ℤ × ℤ :=
  let u := D * if sgn f g = 1 then 1 else 0
  let v := D * if sgn f g = -1 then 1 else 0
  if f = g then b
  else if eval f (plus j) = eval g (plus j) then (b.1, v)
  else if eval f (minus j) = eval g (minus j) then (u, b.2)
  else (u, u)

/-- The final bits for the second position and a summand. For the first position the initial bits
are final. -/
def bits (x y : Word) (j : Fin 3) : ℤ × ℤ :=
  update j x.1 y.1 (if x.2 = y.2 then 0 else 1) (start x.2 y.2)

/-- The entry of the matrix. -/
def entry (x y : Word) : ℝ :=
  ∑ j, lam j * (((start x.1 y.1).1 - (start x.1 y.1).2 : ℤ) : ℝ) +
    ∑ j, lam j * (((bits x y j).1 - (bits x y j).2 : ℤ) : ℝ)

/-- The reserved points where the first labels agree. -/
def agree (x y : Word) : Finset (ZMod 7) :=
  (univ.image plus ∪ univ.image minus).filter fun z => eval x.1 z = eval y.1 z

/-- The word `(0, 0)`, where `0` is the zero function. -/
def zero : Word := ((0, 0), (0, 0))

/-- The identity function. -/
def id' (q : ℕ) : Label q := (0, 1)

theorem setting : a = (1 - a) + 2 * (√2 - a) ∧ Fintype.card Word = 196 := by
  refine ⟨by unfold a; ring, by simp [Word, Label, ZMod.card]⟩

/-- The first difference with `(0, z)` is at position two. -/
theorem first_row : (zero.1 = ((0, 0) : Label 7) ∧ zero.2 ≠ id' 2) ∧
    entry zero ((0, 0), id' 2) = a := by
  refine ⟨by decide, by
    have h : ∀ j, bits zero ((0, 0), id' 2) j = ((![(1, 0), (1, 0), (1, 0)] : Fin 3 → ℤ × ℤ)) j := by decide
    have h1 : start zero.1 ((0, 0)) = ((0, 0) : ℤ × ℤ) := by decide
    unfold entry
    simp only [h, h1, Fin.sum_univ_three, lam]
    simp [a]; try ring⟩

/-- The second labels of `(0, 0)` and `(z, 0)` agree. -/
theorem second_row : (zero.1 ≠ id' 7 ∧ zero.2 = ((0, 0) : Label 2)) ∧
    entry zero (id' 7, (0, 0)) = a := by
  refine ⟨by decide, by
    have h : ∀ j, bits zero (id' 7, (0, 0)) j = ((![(0, 0), (0, 0), (0, 0)] : Fin 3 → ℤ × ℤ)) j := by decide
    have h1 : start zero.1 (id' 7) = ((1, 0) : ℤ × ℤ) := by decide
    unfold entry
    simp only [h, h1, Fin.sum_univ_three, lam]
    simp [a]; try ring⟩

/-- With `(z, z)` the only agreement is at 0. The plus bit for `1 - a` keeps its value one. -/
theorem third_row : agree zero (id' 7, id' 2) = {0} ∧ plus 0 = 0 ∧ lam 0 = 1 - a ∧
    (start zero.2 (id' 2)).1 = 1 ∧ bits zero (id' 7, id' 2) 0 = (1, 0) ∧
    entry zero (id' 7, id' 2) = 1 := by
  refine ⟨by decide, by decide, rfl, by decide, by decide, by
    have h : ∀ j, bits zero (id' 7, id' 2) j = ((![(1, 0), (1, 1), (1, 1)] : Fin 3 → ℤ × ℤ)) j := by decide
    have h1 : start zero.1 (id' 7) = ((1, 0) : ℤ × ℤ) := by decide
    unfold entry
    simp only [h, h1, Fin.sum_univ_three, lam]
    simp [a]; try ring⟩

/-- With `(5 + z, z)` the only agreement is at 2. The plus bit for `√2 - a` keeps its value one. -/
theorem fourth_row : agree zero ((5, 1), id' 2) = {2} ∧ plus 1 = 2 ∧ lam 1 = √2 - a ∧
    (start zero.2 (id' 2)).1 = 1 ∧ bits zero ((5, 1), id' 2) 1 = (1, 0) ∧
    entry zero ((5, 1), id' 2) = √2 := by
  refine ⟨by decide, by decide, rfl, by decide, by decide, by
    have h : ∀ j, bits zero ((5, 1), id' 2) j = ((![(1, 1), (1, 0), (1, 1)] : Fin 3 → ℤ × ℤ)) j := by decide
    have h1 : start zero.1 ((5, 1)) = ((1, 0) : ℤ × ℤ) := by decide
    unfold entry
    simp only [h, h1, Fin.sum_univ_three, lam]
    simp [a]; try ring⟩

/-- With `(6 + z, z)` the only agreement is at 1. The minus bit for `1 - a` keeps its value
zero. -/
theorem fifth_row : agree zero ((6, 1), id' 2) = {1} ∧ minus 0 = 1 ∧ lam 0 = 1 - a ∧
    (start zero.2 (id' 2)).2 = 0 ∧ bits zero ((6, 1), id' 2) 0 = (1, 0) ∧
    entry zero ((6, 1), id' 2) = 1 := by
  refine ⟨by decide, by decide, rfl, by decide, by decide, by
    have h : ∀ j, bits zero ((6, 1), id' 2) j = ((![(1, 0), (1, 1), (1, 1)] : Fin 3 → ℤ × ℤ)) j := by decide
    have h1 : start zero.1 ((6, 1)) = ((1, 0) : ℤ × ℤ) := by decide
    unfold entry
    simp only [h, h1, Fin.sum_univ_three, lam]
    simp [a]; try ring⟩

end FiniteMath.Verification.SymmTextTable
