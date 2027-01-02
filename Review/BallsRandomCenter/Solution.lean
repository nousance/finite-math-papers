module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Review.BallsPicturesProof.Random

@[expose] public section

/-! # A random center has exponentially fewer neighbors

Companion to Paper 8, The largest rank balls in regular binary matrices, the caveats of Section 1. At a fixed
radius a uniform half-full center typically has exponentially fewer neighbors than X₀. -/

noncomputable section
namespace FiniteMath.Verification.BallsRandomCenter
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

/-- For every radius there is c > 0 such that along the even orders n = 2h the share of the half-full
tables X with B_r(X) > e^(-cn) B_r(X₀) tends to zero. -/
theorem random_center {r : ℕ} (hr : 1 ≤ r) : ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun h : ℕ =>
    (#{X : Table (2 * h) | Half X ∧
        Real.exp (-(c * (2 * h : ℕ))) * #(ball r (center (2 * h))) < #(ball r X)} : ℝ) /
      #{X : Table (2 * h) | Half X}) Filter.atTop (nhds 0) := _root_.BallsPictures.random_center hr

end FiniteMath.Verification.BallsRandomCenter
