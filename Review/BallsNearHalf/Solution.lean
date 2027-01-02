module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Review.BallsNearHalfProof.Taylor

@[expose] public section

/-! # The largest ball of radius one near half density

Companion to Paper 8, The largest rank balls in regular binary matrices, the two paragraphs after Proposition 8.1.
M(n, d) is the largest B₁(X) over the squares X of order n with every line sum d, and z = n - 2d. -/

noncomputable section
namespace FiniteMath.Verification.BallsNearHalf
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

/-- log(M(n, d) - 1) = (2n - √(2nz)) log 2 - z/2 - log n + O(1 + z^(3/2) / √n) with one constant for all
1 ≤ z ≤ n/10. -/
theorem near_half : ∃ C : ℝ, ∀ n d : ℕ, 1 ≤ (n : ℝ) - 2 * d → 10 * ((n : ℝ) - 2 * d) ≤ n →
    |Real.log ((M n d : ℝ) - 1) -
        ((2 * n - √(2 * n * (n - 2 * d))) * Real.log 2 - (n - 2 * d) / 2 - Real.log n)| ≤
      C * (1 + (n - 2 * d) * √(n - 2 * d) / √n) := BallsNear.near_half

/-- At odd order n = 2d + 1 the logarithm in bits is 2n - log₂ n - √(2n) + O(1). -/
theorem odd_order : ∃ C : ℝ, ∀ n d : ℕ, n = 2 * d + 1 → 10 ≤ n →
    |Real.logb 2 ((M n d : ℝ) - 1) - (2 * n - √(2 * n) - Real.logb 2 n)| ≤ C := BallsNear.odd_order

end FiniteMath.Verification.BallsNearHalf
