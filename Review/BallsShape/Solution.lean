module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Bounds.Basic
public import Review.BallsShapeProof.Final

@[expose] public section

/-! # When is the largest score enough?

Companion to Paper 8, Rank distance in regular binary matrices, the theorem on tables that pass a
pattern test. The ball around X consists of the tables with the same line sums d whose difference
from X has real rank at most r. Up to an exponentially smaller number it is the union of
the fibers obtained by refilling r + 1 rows or r + 1 columns. The constants depend only on r and on
the bound eta for the density. -/

noncomputable section
namespace FiniteMath.Verification.BallsShape
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- All line sums are d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def tables (n d : ℕ) : Finset (Table n) := univ.filter fun X => Regular X d

def transpose {n : ℕ} (X : Table n) : Table n := fun i j => X j i

/-- The tables that agree with X outside the rows in I. -/
def rowFiber {n : ℕ} (d : ℕ) (I : Finset (Fin n)) (X : Table n) : Finset (Table n) :=
  (tables n d).filter fun Y => ∀ i, i ∉ I → ∀ j, Y i j = X i j

/-- The tables that agree with X outside the columns in I. -/
def colFiber {n : ℕ} (d : ℕ) (I : Finset (Fin n)) (X : Table n) : Finset (Table n) :=
  (tables n d).filter fun Y => ∀ j, j ∉ I → ∀ i, Y i j = X i j

/-- The number of ones of column j in the rows I. -/
def ones {n : ℕ} (X : Table n) (I : Finset (Fin n)) (j : Fin n) : ℕ := #{i ∈ I | X i j = true}

/-- The score of the rows I: the sum over the columns of log binom(h, t_j). For a column index use
the transposed table. -/
def score {n : ℕ} (I : Finset (Fin n)) (X : Table n) : ℝ :=
  ∑ j, Real.log ((#I).choose (ones X I j))

/-- The mean of log binom(h, B) for B binomial with parameters h and p. -/
def mean (h : ℕ) (p : ℝ) : ℝ :=
  ∑ t ∈ range (h + 1), (h.choose t : ℝ) * p ^ t * (1 - p) ^ (h - t) * Real.log (h.choose t)

def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- The ball of radius r around X, including X. -/
def ball {n : ℕ} (r d : ℕ) (X : Table n) : Finset (Table n) :=
  (tables n d).filter fun Y => (difference Y X).rank ≤ r

/-- The members of the ball that lie in no fiber over r + 1 rows or r + 1 columns. -/
def outside {n : ℕ} (r d : ℕ) (X : Table n) : Finset (Table n) := (ball r d X).filter fun Y =>
  ∀ I : Finset (Fin n), #I = r + 1 → Y ∉ rowFiber d I X ∧ Y ∉ colFiber d I X

/-- On any set A of at most k rows each word z has frequency within gamma of the probability of z
under independent bits of parameter p. Only the values of z on A matter. -/
def Patterns {n : ℕ} (k : ℕ) (γ p : ℝ) (X : Table n) : Prop :=
  ∀ A : Finset (Fin n), #A ≤ k → ∀ z : Fin n → Bool,
    |(#{j | ∀ i ∈ A, X i j = z i} : ℝ) - n * ∏ i ∈ A, (if z i then p else 1 - p)| ≤ γ * n

/-- The three claims, with the same constants. The last one says that the logarithm of the size of
the ball is the largest score over all sets of r + 1 rows and all sets of r + 1 columns, up to
C log n. -/
theorem shape (r : ℕ) (hr : 1 ≤ r) (η : ℝ) (hη : 0 < η) :
    ∃ (k : ℕ) (γ c C : ℝ) (N : ℕ), 0 < γ ∧ 0 < c ∧
      ∀ n : ℕ, N ≤ n → ∀ (d : ℕ) (X : Table n), η ≤ (d : ℝ) / n → (d : ℝ) / n ≤ 1 - η →
        Regular X d → Patterns k γ (d / n) X → Patterns k γ (d / n) (transpose X) →
        |(#(ball r d X) : ℝ) - ∑ I ∈ powersetCard (r + 1) (univ : Finset (Fin n)),
            ((#(rowFiber d I X) : ℝ) + #(colFiber d I X))| ≤
          Real.exp ((mean (r + 1) (d / n) - c) * n) ∧
        (#(outside r d X) : ℝ) ≤ Real.exp ((mean (r + 1) (d / n) - c) * n) ∧
        ∀ M, IsGreatest {s | ∃ I : Finset (Fin n), #I = r + 1 ∧
            (s = score I X ∨ s = score I (transpose X))} M →
          |Real.log #(ball r d X) - M| ≤ C * Real.log n := _root_.BallsShape.shape r hr η hη

end FiniteMath.Verification.BallsShape
