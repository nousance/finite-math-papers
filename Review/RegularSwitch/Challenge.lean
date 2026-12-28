module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Rank-raising switches in regular binary matrices

Paper 8, Lemma 2.1. The rows and columns can be any finite nonempty index sets.
The matrix has real entries. One orientation suffices since the two columns can
be taken in either order. A move is defined by its four entries and the update
it performs, independently of the rank of either matrix. -/

noncomputable section
namespace FiniteMath.Verification.RegularSwitch

open Matrix Module Finset
open scoped Classical Matrix

variable {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- Every line contains the fraction p of ones. -/
def Regular (A : Matrix I J ℝ) (p : ℝ) : Prop :=
  (∀ i a, A i a = 0 ∨ A i a = 1) ∧
  (∀ i, ∑ a, A i a = p * Fintype.card J) ∧
  (∀ a, ∑ i, A i a = p * Fintype.card I)

def Checker (A : Matrix I J ℝ) (i j : I) (a b : J) : Prop :=
  A i a = 1 ∧ A i b = 0 ∧ A j a = 0 ∧ A j b = 1

/-- Replace the diagonal pair of ones in this two by two square by the other pair. -/
def switched (A : Matrix I J ℝ) (i j : I) (a b : J) : Matrix I J ℝ :=
  A + vecMulVec (Pi.single j 1 - Pi.single i 1) (Pi.single a 1 - Pi.single b 1)

def Move (A B : Matrix I J ℝ) : Prop :=
  ∃ i j a b, Checker A i j a b ∧ B = switched A i j a b

/-- An arbitrary sequence of exactly t legal switches. -/
def Steps (A : Matrix I J ℝ) : ℕ → Matrix I J ℝ → Prop
  | 0, B => B = A
  | t + 1, B => ∃ C, Steps A t C ∧ Move C B

omit [Nonempty I] [Nonempty J] in
/-- A move preserves both margins and can increase the rank by at most one. -/
theorem move_bound {A B : Matrix I J ℝ} {p : ℝ} (hA : Regular A p) (h : Move A B) :
    Regular B p ∧ B.rank ≤ A.rank + 1 := by
  sorry

/-- Existence of a rank-raising move, excluding only the exceptional triple. -/
theorem raise_one {A : Matrix I J ℝ} {p : ℝ} (hA : Regular A p)
    (hp : 0 < p) (hq : p < 1)
    (hdef : A.rank < min (Fintype.card I) (Fintype.card J))
    (hex : ¬(Fintype.card I = 4 ∧ Fintype.card J = 4 ∧ p = 1 / 2 ∧ A.rank = 3)) :
    ∃ B, Move A B ∧ Regular B p ∧ B.rank = A.rank + 1 := by
  sorry

/-- The exact distance to any higher rank outside the exceptional margin class. -/
theorem shortest {A : Matrix I J ℝ} {p : ℝ} (hA : Regular A p)
    (hp : 0 < p) (hq : p < 1)
    (hex : ¬(Fintype.card I = 4 ∧ Fintype.card J = 4 ∧ p = 1 / 2))
    {r : ℕ} (lo : A.rank ≤ r) (hi : r ≤ min (Fintype.card I) (Fintype.card J)) :
    (∃ B, Steps A (r - A.rank) B ∧ Regular B p ∧ B.rank = r) ∧
    (∀ t B, Steps A t B → B.rank = r → r - A.rank ≤ t) := by
  sorry

/-- In the exceptional class full rank is impossible. -/
theorem four_exception (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : Regular A (1/2)) : A.rank ≤ 3 := by
  sorry

end FiniteMath.Verification.RegularSwitch
