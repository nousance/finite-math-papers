module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! # Edge positions reserved for completing a symmetric binary matrix

Paper 11. Given a graph of adjustable edges, when does every assignment
to the other edges allow an adjacency matrix of rank at least t? -/

noncomputable section
namespace FiniteMath.Verification.SymmetricPositions
open Finset Equiv
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Graph (A : Matrix ι ι ℚ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧ ∀ i j, A i j = 0 ∨ A i j = 1

/-- Two completions differ only where the given relation allows changes. -/
def Agrees (E : ι → ι → Prop) (A B : Matrix ι ι ℚ) : Prop :=
  ∀ i j, ¬ E i j → B i j = A i j

def Universal (E : ι → ι → Prop) (t : ℕ) : Prop :=
  ∀ A : Matrix ι ι ℚ, Graph A →
    ∃ B : Matrix ι ι ℚ, Graph B ∧ Agrees E A B ∧ t ≤ B.rank

/-- A permutation on at least t vertices, with every step along an edge. -/
def Covers (E : ι → ι → Prop) (t : ℕ) : Prop :=
  ∃ (s : Finset ι) (σ : Perm ↥s), t ≤ s.card ∧ ∀ i, E i.val (σ i).val

/-- Fix every other edge arbitrarily. The edges of one spanning
permutation suffice to obtain a nonsingular completion. -/
theorem complete (A : Matrix ι ι ℚ) (hA : Graph A)
    (σ : Perm ι) (hs : ∀ i, σ i ≠ i) :
    ∃ B, Graph B ∧ Agrees (fun i j => σ i = j ∨ σ j = i) A B ∧ B.det ≠ 0 := by
  sorry

/-- The exact criterion for a possibly lower rank target. -/
theorem criterion (E : ι → ι → Prop) (hE : ∀ i j, E i j → E j i)
    (h0 : ∀ i, ¬ E i i) (t : ℕ) : Universal E t ↔ Covers E t := by
  sorry

/-- The all-zero input is already a complete test for the worst case. -/
theorem zero_test (E : ι → ι → Prop) (hE : ∀ i j, E i j → E j i)
    (h0 : ∀ i, ¬ E i i) (t : ℕ) :
    Universal E t ↔ ∃ B : Matrix ι ι ℚ, Graph B ∧ Agrees E 0 B ∧ t ≤ B.rank := by
  sorry

/-- Choose the readout coordinates before seeing the fixed edge values.
For every such input one completion makes the selected vector recoverable
from its neighbor sums, for *all* rational signals, after subtracting the
known contribution of vertices outside the selected set. -/
theorem readout (E : ι → ι → Prop) (hE : ∀ i j, E i j → E j i)
    (h0 : ∀ i, ¬ E i i) (t : ℕ) :
    Universal E t ↔ ∃ s : Finset ι, t ≤ s.card ∧
      ∀ A : Matrix ι ι ℚ, Graph A → ∃ B, Graph B ∧ Agrees E A B ∧
        Function.Bijective (B.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).mulVec := by
  sorry

end FiniteMath.Verification.SymmetricPositions
