module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BallsFillingProof.Average

@[expose] public section

/-! # Refilling h lines of a regular binary table

Companion to Paper 8, Rank distance in regular binary matrices. The number of ways to refill h
erased rows or columns, the average of its logarithm over all choices of h rows, and the bound
for families in which erased rows can be restored. Tables have n rows and n columns, with exactly
d ones on every line, and p = d/n. -/

noncomputable section
namespace FiniteMath.Verification.BallsFilling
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

/-- The number of fillings, for every table and every set of h rows or of h columns. -/
theorem filling_size (h : ℕ) (hh : 1 ≤ h) : ∃ c : ℝ, 0 < c ∧
    ∀ (n d : ℕ) (X : Table n), Regular X d → ∀ I : Finset (Fin n), #I = h →
      (c * (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) * Real.exp (score I X) ≤ #(rowFiber d I X) ∧
        (#(rowFiber d I X) : ℝ) ≤ Real.exp (score I X)) ∧
      (c * (n : ℝ) ^ (-(((h : ℝ) - 1) / 2)) * Real.exp (score I (transpose X)) ≤ #(colFiber d I X) ∧
        (#(colFiber d I X) : ℝ) ≤ Real.exp (score I (transpose X))) := BallsFill.filling_size h hh

/-- For each table the average score over the sets of h rows is n mu + O_h(1). -/
theorem average_score (h : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (n d : ℕ) (X : Table n), 1 ≤ n → h ≤ n → Regular X d →
      |(∑ I ∈ powersetCard h univ, score I X) / (n.choose h : ℝ) - n * mean h (d / n)| ≤ C := BallsFill.average h

/-- A table that agrees with X outside r + 1 rows, or outside r + 1 columns, is within rank
distance r. -/
theorem fiber_in_ball {n d r : ℕ} {X Y : Table n} (hX : Regular X d) (hY : Regular Y d)
    (I : Finset (Fin n)) (hI : #I = r + 1) :
    ((∀ i, i ∉ I → ∀ j, Y i j = X i j) → (difference Y X).rank ≤ r) ∧
      ((∀ j, j ∉ I → ∀ i, Y i j = X i j) → (difference Y X).rank ≤ r) := ⟨fun h => BallsFill.row_rank hX hY I hI h, fun h => BallsFill.col_rank hX hY I hI h⟩

/-- A family K that has at most M members in the fiber of any table on any h rows. The case M = 1
says that a kept table can be identified among the kept tables after erasing any h rows. -/
theorem quick (h : ℕ) (hh : 1 ≤ h) : ∃ C : ℝ, 0 < C ∧
    ∀ (n d M : ℕ) (K : Finset (Table n)), h ≤ n → K ⊆ tables n d →
      (∀ X ∈ tables n d, ∀ I : Finset (Fin n), #I = h → #{Y ∈ K | Y ∈ rowFiber d I X} ≤ M) →
      (#K : ℝ) ≤ M * C * (n : ℝ) ^ (((h : ℝ) - 1) / 2) * Real.exp (-(n * mean h (d / n))) *
        #(tables n d) := BallsFill.quick h hh

/-- The same bound for families in which distinct members have difference rank greater than r. -/
theorem separated (r : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (n d : ℕ) (K : Finset (Table n)), r + 1 ≤ n → K ⊆ tables n d →
      (∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → r < (difference Y X).rank) →
      (#K : ℝ) ≤ C * (n : ℝ) ^ ((r : ℝ) / 2) * Real.exp (-(n * mean (r + 1) (d / n))) *
        #(tables n d) := BallsFill.separated_bound r

end FiniteMath.Verification.BallsFilling
