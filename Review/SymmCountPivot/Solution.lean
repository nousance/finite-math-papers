module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SymmCountPivotProof.Count

@[expose] public section

/-! # Pivots, compatible columns and the greedy count

Paper 11, Lemma 3.1, the bound (6) and Lemma E.3. A symmetric
matrix of rank `s` is determined by an invertible principal block `U` of
order `s` and the remaining columns at these `s` indices. -/

noncomputable section
namespace FiniteMath.Verification.SymmCountPivot
open Finset
open scoped Classical

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

def rational {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good {n : ℕ} (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

/-- Symmetric 0/1 matrices of order `n` and rank `t`, or at most `t`. -/
def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

abbrev Cube (s : ℕ) := Fin s → Bool

def value {s : ℕ} (x : Cube s) : Fin s → ℚ := fun i => if x i then 1 else 0

/-- Two columns are compatible if the entry they determine is 0 or 1. -/
def Compatible {s : ℕ} (U : Board s) (x y : Cube s) : Prop :=
  value x ⬝ᵥ (rational U)⁻¹.mulVec (value y) = 0 ∨
    value x ⬝ᵥ (rational U)⁻¹.mulVec (value y) = 1

/-- Symmetric 0/1 matrices invertible over the rationals, free diagonal. -/
def pivots (s : ℕ) : Finset (Board s) :=
  univ.filter fun U => Good U false ∧ IsUnit (rational U)

/-- The number `T(U,R)` of ordered lists compatible in every pair. -/
def lists {s : ℕ} (U : Board s) (R : ℕ) : ℕ :=
  Fintype.card {z : Fin R → Cube s // ∀ i j, i < j → Compatible U (z i) (z j)}

/-- The points of `X` compatible with more than `2^(-L) |X|` points of `X`. -/
def heavy {s : ℕ} (U : Board s) (L : ℕ) (X : Finset (Cube s)) : Finset (Cube s) :=
  X.filter fun y => (2:ℝ)⁻¹ ^ L * X.card < ((X.filter fun x => Compatible U x y).card : ℝ)

/-- The largest size of a heavy set. -/
def heavyMax {s : ℕ} (U : Board s) (L : ℕ) : ℕ :=
  (univ : Finset (Finset (Cube s))).sup fun X => (heavy U L X).card

/-- Lemma 3.1. The block on a row basis and a column basis is invertible,
and it recovers the matrix from those rows and columns. -/
theorem rank_factorisation {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (B : Matrix m n K) (I : Finset m) (J : Finset n)
    (hI : Submodule.span K (B.row '' I) = Submodule.span K (Set.range B.row))
    (hJ : Submodule.span K (B.col '' J) = Submodule.span K (Set.range B.col))
    (cI : I.card = B.rank) (cJ : J.card = B.rank) :
    ∃ P : Matrix J I K,
      (B.submatrix (fun i : I => i.1) (fun j : J => j.1)) * P = 1 ∧
      P * (B.submatrix (fun i : I => i.1) (fun j : J => j.1)) = 1 ∧
      B = B.submatrix id (fun j : J => j.1) * P * B.submatrix (fun i : I => i.1) id := by
  classical
  have h1 : Set.range (B.row ∘ fun i : I => i.1) = B.row '' I := by ext v; simp
  have h2 : Set.range (B.col ∘ fun j : J => j.1) = B.col '' J := by ext v; simp
  exact FiniteMath.SymmCount.rank_factor B _ _
    (by rw [h1, hI]; exact Submodule.subset_span) (by rw [h2, hJ]; exact Submodule.subset_span)
    (by simpa using cI) (by simpa using cJ)

/-- The bound (6), for both diagonal conventions. -/
theorem pivot_sum (n s : ℕ) (hollow : Bool) :
    (family n s hollow true).card ≤ n.choose s * ∑ U ∈ pivots s, lists U (n-s) := by
  exact FiniteMath.SymmCount.pivot_sum n s hollow

/-- The heavy set of the one-point set containing zero is not empty. -/
theorem one_le_heavyMax {s : ℕ} (U : Board s) (L : ℕ) (hL : 1 ≤ L) : 1 ≤ heavyMax U L := by
  exact FiniteMath.SymmCount.one_le_heavyMax U L hL

/-- Lemma E.3 over ℚ for positive integer `L`. -/
theorem greedy {s : ℕ} (U : Board s) (hU : U ∈ pivots s) (L : ℕ) (hL : 1 ≤ L) (R : ℕ) :
    (lists U R : ℝ) ≤
      (2:ℝ) ^ ((R:ℝ) + s * ((s:ℝ) / L + 1)) * (heavyMax U L : ℝ) ^ R := by
  exact FiniteMath.SymmCount.greedy U hU L hL R

end FiniteMath.Verification.SymmCountPivot
