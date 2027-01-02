module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Review.BallsPicturesProof.Log

@[expose] public section

/-! # The largest ball at radius one on the logarithmic scale

Companion to Paper 8, The largest rank balls in regular binary matrices, Section 1.2: at half density the
largest count at radius one has base-two logarithm 2n - log₂ n + O(1). -/

noncomputable section
namespace FiniteMath.Verification.BallsLogarithm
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

/-- The largest number B_r(X) over all half-full X of order n. -/
def largest (r n : ℕ) : ℕ := ({X : Table n | Half X} : Finset (Table n)).sup fun X => #(ball r X)

/-- The bounded term converges: along the even orders n = 2h, log₂ of the largest count minus
2n - log₂ n tends to log₂(2/π). -/
theorem largest_logarithm : Filter.Tendsto
    (fun h : ℕ => Real.logb 2 (largest 1 (2 * h)) - (2 * (2 * h : ℕ) - Real.logb 2 (2 * h : ℕ))) Filter.atTop
    (nhds (Real.logb 2 (2 / Real.pi))) := _root_.BallsPictures.log_most

end FiniteMath.Verification.BallsLogarithm
