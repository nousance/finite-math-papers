module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Review.BallsCrossingProof.Cross

@[expose] public section

/-! # Where the preferred shape changes

Companion to Paper 8, The largest rank balls in regular binary matrices, Proposition 8.1.
For n/3 < d < n/2 the two expressions in the maximum in (10) compare the equal and the unequal
shape. Their order changes once, at a density near 0.397364. -/

noncomputable section
namespace FiniteMath.Verification.BallsCrossing
open Finset
open scoped Classical

/-- F(u, v) = (u + v) log (u + v) - u log u - v log v. -/
def F (u v : ℝ) : ℝ := (u + v) * Real.log (u + v) - u * Real.log u - v * Real.log v

/-- The first expression: 4 (q - R / √2) log 2 with q = n - d, z = n - 2d and R = √(qz). -/
def equalClasses (n d : ℝ) : ℝ :=
  4 * (n - d - √((n - d) * (n - 2 * d)) / √2) * Real.log 2

/-- The second expression: 2 F(d, q - √(dz)). -/
def unequalClasses (n d : ℝ) : ℝ := 2 * F d (n - d - √(d * (n - 2 * d)))

/-- The first expression is larger below density p and the second above it. -/
def Separates (p n d : ℝ) : Prop :=
  (d / n < p → unequalClasses n d < equalClasses n d) ∧
    (p < d / n → equalClasses n d < unequalClasses n d)

/-- One p between 1/3 and 1/2 separates the two shapes, for all real orders and degrees. It lies
within 5e-7 of 0.397364. No other number does so even for integers n and d. -/
theorem crossing : ∃ p : ℝ, 1 / 3 < p ∧ p < 1 / 2 ∧ |p - 0.397364| < 5e-7 ∧
    (∀ n d : ℝ, n / 3 < d → d < n / 2 → Separates p n d) ∧
    ∀ p' : ℝ, 1 / 3 < p' → p' < 1 / 2 →
      (∀ n d : ℕ, (n : ℝ) / 3 < d → (d : ℝ) < n / 2 → Separates p' n d) → p' = p := by
  obtain ⟨p, h1, h2, h3, h4⟩ := BallsCross.crossing
  exact ⟨p, h1, h2, h3, h4, fun p' h1' h2' h' =>
    BallsCross.splits_unique h1' h2' h1 h2 h' (fun n d => h4 n d)⟩

end FiniteMath.Verification.BallsCrossing
