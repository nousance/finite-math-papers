module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BallsBlockProof.Block

@[expose] public section

/-! # A table where the fibers miss almost the entire ball

Companion to Paper 8, Rank distance in regular binary matrices. At density one half there is a
table with about exp((r + 1) n log 2) neighbors of difference rank at most r. On every table the
fibers over r + 1 rows or r + 1 columns contain together at most 2 binom(n, r + 1) 2^(r n)
tables. -/

noncomputable section
namespace FiniteMath.Verification.BallsBlock
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- All line sums are d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def tables (n d : ℕ) : Finset (Table n) := univ.filter fun X => Regular X d

/-- The tables that agree with X outside the rows in I. -/
def rowFiber {n : ℕ} (d : ℕ) (I : Finset (Fin n)) (X : Table n) : Finset (Table n) :=
  (tables n d).filter fun Y => ∀ i, i ∉ I → ∀ j, Y i j = X i j

/-- The tables that agree with X outside the columns in I. -/
def colFiber {n : ℕ} (d : ℕ) (I : Finset (Fin n)) (X : Table n) : Finset (Table n) :=
  (tables n d).filter fun Y => ∀ j, j ∉ I → ∀ i, Y i j = X i j

def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- The ball of radius r around X, including X. -/
def ball {n : ℕ} (r d : ℕ) (X : Table n) : Finset (Table n) :=
  (tables n d).filter fun Y => (difference Y X).rank ≤ r

/-- For 4r dividing n there is a table of order n with all line sums n/2 and at least
exp((r + 1) n log 2 - C_r log n) tables in its ball of radius r. -/
theorem block_example (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → 4 * r ∣ n → ∃ X : Table n, Regular X (n / 2) ∧
      Real.exp ((r + 1) * n * Real.log 2 - C * Real.log n) ≤ #(ball r (n / 2) X) := BallsBlk.many r hr

/-- The union of all fibers over r + 1 rows or over r + 1 columns is small on every table. -/
theorem fibers_small {n d : ℕ} (r : ℕ) {X : Table n} (hX : Regular X d) :
    #((ball r d X).filter fun Y => ∃ I : Finset (Fin n), #I = r + 1 ∧
        (Y ∈ rowFiber d I X ∨ Y ∈ colFiber d I X)) ≤
      2 * n.choose (r + 1) * 2 ^ (r * n) := BallsBlk.union_small hX

end FiniteMath.Verification.BallsBlock
