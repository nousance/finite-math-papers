module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Review.BallsFamiliesProof.Family

@[expose] public section

/-! # Which centers keep a positive fraction of the largest ball

Companion to Paper 8, The largest rank balls in regular binary matrices, the last paragraph of Section 3. A
family of half-full tables of any even orders keeps a positive fraction of the largest ball exactly when
deleting a bounded number of lines leaves a two-block pattern. -/

noncomputable section
namespace FiniteMath.Verification.BallsFamilies
open Finset Matrix
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- Y - X as a real matrix. -/
def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- The tables with the individual line sums of X at rank distance at most r from X. Their number
is B_r(X). -/
def ball {n : ℕ} (r : ℕ) (X : Table n) : Finset (Table n) :=
  {Y : Table n | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧
    (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧ (difference Y X).rank ≤ r}

/-- Every line is half full. -/
def Half {n : ℕ} (X : Table n) : Prop :=
  (∀ i, 2 * #{j | X i j = true} = n) ∧ ∀ j, 2 * #{i | X i j = true} = n

/-- Two all-one diagonal blocks of side n/2 and zeros elsewhere. -/
def center (n : ℕ) : Table n := fun i j => decide (i.val < n / 2 ↔ j.val < n / 2)

/-- Deleting the rows R and the columns C, at most k lines, leaves a two-block pattern: 1 - 2X is the product
of the signs (-1)^σ and (-1)^τ on the remaining positions. -/
def TwoBlocksWithout {n : ℕ} (k : ℕ) (X : Table n) : Prop :=
  ∃ (R C : Finset (Fin n)) (σ τ : Fin n → Bool), #R + #C ≤ k ∧ ∀ i ∉ R, ∀ j ∉ C, X i j = xor (σ i) (τ j)

/-- F n is the part of the family of order n. -/
theorem positive_fraction {r : ℕ} (hr : 1 ≤ r) (F : ∀ n, Set (Table n))
    (hF : ∀ n, ∀ X ∈ F n, 1 ≤ n ∧ Even n ∧ Half X) :
    (∃ c : ℝ, 0 < c ∧ ∀ n, ∀ X ∈ F n, c * #(ball r (center n)) ≤ (#(ball r X) : ℝ)) ↔
      ∃ k : ℕ, ∀ n, ∀ X ∈ F n, TwoBlocksWithout k X := _root_.BallsFamilies.family hr F hF

end FiniteMath.Verification.BallsFamilies
