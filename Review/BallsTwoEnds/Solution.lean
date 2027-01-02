module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Basic
public import Review.BallsTwoEndsProof.Arc

@[expose] public section

/-! # The two competing rectangles

Companion to Paper 8, The largest rank balls in regular binary matrices, Lemma 7.1 (the maximum on
the arc). For n/3 < d < n/2 put q = n - d and z = n - 2d. The entropy 2F(q - x, q - y) on the arc of
radius R = √(qz) with x, y ≥ z is largest at one of the two ends. -/

noncomputable section
namespace FiniteMath.Verification.BallsTwoEnds
open Finset
open scoped Classical

/-- F(u, v) = (u + v) log (u + v) - u log u - v log v. -/
def F (u v : ℝ) : ℝ := (u + v) * Real.log (u + v) - u * Real.log u - v * Real.log v

/-- The first expression: 4 (q - R / √2) log 2. -/
def equalClasses (n d : ℝ) : ℝ :=
  4 * (n - d - √((n - d) * (n - 2 * d)) / √2) * Real.log 2

/-- The second expression: 2 F(d, q - √(dz)). -/
def unequalClasses (n d : ℝ) : ℝ := 2 * F d (n - d - √(d * (n - 2 * d)))

/-- The maximum on the arc is the larger of the two expressions. -/
theorem two_ends (n d : ℝ) (h1 : n / 3 < d) (h2 : d < n / 2) :
    IsGreatest {e | ∃ x y, x ^ 2 + y ^ 2 = √((n - d) * (n - 2 * d)) ^ 2 ∧
        n - 2 * d ≤ x ∧ n - 2 * d ≤ y ∧ e = 2 * F (n - d - x) (n - d - y)}
      (max (equalClasses n d) (unequalClasses n d)) := BallsArc.two_ends n h1 h2

end FiniteMath.Verification.BallsTwoEnds
