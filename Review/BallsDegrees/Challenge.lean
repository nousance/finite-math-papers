module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! # The largest ball of radius one at every degree

Companion to Paper 8, The largest rank balls in regular binary matrices, Theorem 6.1, complete: the
bound (8) with its equality cases, and the comparison (9) with (10) for all degrees 1 ≤ d ≤ n/2.
M(n, d) is the largest B₁(X) over the squares X of order n with every line sum d. -/

noncomputable section
namespace FiniteMath.Verification.BallsDegrees
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

def row {n : ℕ} (X : Table n) (i : Fin n) : Finset (Fin n) := univ.filter (fun j => X i j = true)
def col {n : ℕ} (X : Table n) (j : Fin n) : Finset (Fin n) := univ.filter (fun i => X i j = true)

/-- Every line sum is d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, (row X i).card = d) ∧ (∀ j, (col X j).card = d)

def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- B_r(X): the tables with the individual line sums of X at rank distance at most r from X. -/
def ball {n : ℕ} (r : ℕ) (X : Table n) : ℕ :=
  #{Y : Table n | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧
    (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧ (difference Y X).rank ≤ r}

/-- M(n, d), the largest ball of radius one. -/
def M (n d : ℕ) : ℕ := (univ.filter fun X : Table n => Regular X d).sup fun X => ball 1 X

/-- Up to permutations of the rows and of the columns: n/d all-one diagonal blocks of side d and zeros
elsewhere. -/
def DiagonalBlocks {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  d ∣ n ∧ ∃ e f : Equiv.Perm (Fin n), ∀ i j, X i j = true ↔ (e i : ℕ) / d = (f j : ℕ) / d

/-- The right side of (8): (nq / 2d²) (binom(2d, d) - 1)² with q = n - d. -/
def bound (n d : ℕ) : ℝ := n * (n - d) / (2 * d ^ 2) * ((Nat.choose (2 * d) d : ℝ) - 1) ^ 2

/-- F(u, v) = (u + v) log (u + v) - u log u - v log v. -/
def F (u v : ℝ) : ℝ := (u + v) * Real.log (u + v) - u * Real.log u - v * Real.log v

/-- R = √(qz) with q = n - d and z = n - 2d. -/
def R (n d : ℝ) : ℝ := √((n - d) * (n - 2 * d))

/-- (10): 4 d log 2 for d ≤ n/3 or d = n/2, and
max {4 (q - R/√2) log 2, 2 F(d, q - √(dz))} for n/3 < d < n/2. -/
def G (n d : ℕ) : ℝ :=
  if 3 * d ≤ n ∨ n = 2 * d then 4 * d * Real.log 2
  else max (4 * (n - d - R n d / √2) * Real.log 2) (2 * F d (n - d - √(d * (n - 2 * d))))

/-- Theorem 6.1. For 1 ≤ d ≤ n/2 the bound (8) holds, with equality exactly when d divides n, and the
only tables attaining it consist of all-one diagonal blocks of side d, up to permutations. Moreover (9)
holds with absolute constants c and C. -/
theorem degrees :
    (∀ n d : ℕ, 0 < d → 2 * d ≤ n →
      (M n d : ℝ) - 1 ≤ bound n d ∧ ((M n d : ℝ) - 1 = bound n d ↔ d ∣ n) ∧
        ∀ X : Table n, Regular X d → ((ball 1 X : ℝ) - 1 = bound n d ↔ DiagonalBlocks X d)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n d : ℕ, 0 < d → 2 * d ≤ n →
      c * ((n : ℝ) ^ 2 / d ^ 3 * Real.exp (G n d)) ≤ M n d - 1 ∧
        (M n d : ℝ) - 1 ≤ C * ((n : ℝ) ^ 2 / d ^ 3 * Real.exp (G n d)) := by
  sorry

end FiniteMath.Verification.BallsDegrees
