module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Counts at each rank without a size condition

Bounds for the number of zero-one matrices of each size and each real rank. The lower bound
counts the matrices whose nonzero rows, or nonzero columns, form exactly `j` classes independent
modulo two. It is exact up to rank two. The upper bound counts all matrices by their rank modulo
two. Matrices of signs reduce to matrices of bits with one row and one column fewer. -/

noncomputable section
namespace FiniteMath.Verification.CorankFinite

open Finset

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def bits (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 0 ∨ A i j = 1}

def signs (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 1 ∨ A i j = -1}

/-- Partitions of `x` lines and a distinguished zero into `j + 1` classes. -/
def s (x j : ℕ) : ℕ := Nat.stirlingSecond (x + 1) (j + 1)

/-- Independent lists of `j` vectors of length `x` modulo two. -/
def T (x j : ℕ) : ℕ := ∏ i ∈ range j, (2 ^ x - 2 ^ i)

/-- The lower bound. -/
def C (M N j : ℕ) : ℤ := s M j * T N j + s N j * T M j - s M j * s N j * T j j

/-- The number of zero-one matrices of real rank `j`. -/
def exactCount (M N j : ℕ) : ℕ := {A ∈ bits M N | A.rank = j}.ncard

/-- The number of zero-one matrices of real rank at most `j`. -/
def tailCount (M N j : ℕ) : ℕ := {A ∈ bits M N | A.rank ≤ j}.ncard

theorem lower (M N j : ℕ) : C M N j ≤ exactCount M N j := by
  sorry

theorem lower_exact (M N : ℕ) {j : ℕ} (hj : j ≤ 2) : (exactCount M N j : ℤ) = C M N j := by
  sorry

theorem upper (M N j : ℕ) :
    (tailCount M N j : ℝ) ≤ ∑ i ∈ range (j + 1), (T M i * T N i : ℝ) / T i i := by
  sorry

theorem upper_exact (M N j : ℕ) :
    (exactCount M N j : ℝ) ≤ ∑ i ∈ range (j + 1), (T M i * T N i : ℝ) / T i i -
      ∑ i ∈ range j, (C M N i : ℝ) := by
  sorry

/-- The reduction from signs to bits. -/
theorem signs_to_bits (M N j : ℕ) :
    {A ∈ signs (M + 1) (N + 1) | A.rank = j + 1}.ncard = 2 ^ (M + N + 1) * exactCount M N j ∧
    {A ∈ signs (M + 1) (N + 1) | A.rank ≤ j + 1}.ncard = 2 ^ (M + N + 1) * tailCount M N j := by
  sorry

/-- A square of signs of order seven has rank at most three with this probability. -/
theorem seven : ({A ∈ signs 7 7 | A.rank ≤ 3}.ncard : ℝ) / (signs 7 7).ncard =
    28309 / 1073741824 := by
  sorry

end FiniteMath.Verification.CorankFinite
