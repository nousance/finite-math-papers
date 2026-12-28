module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# The sharp count and biased rank estimates

Theorems 1.1 and 8.1 of Paper 11 with no additive covering hypothesis.
The two Boolean parameters select zero or free diagonal and exact or
cumulative rank. All logarithms are to base two.
-/

noncomputable section
namespace Paper11
open Finset
open scoped Classical Pointwise

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℝ) : ℝ := Real.logb 2 (s+2)

/-- The leading term `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

def rational {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good {n : ℕ} (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

/-- The matrices counted by `N(n, = t)`, `N(n, ≤ t)` and by `N₀`. -/
def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

/-- `M = n(n-1)/2`, the number of entries above the diagonal. -/
def edges (n : ℝ) : ℝ := n*(n-1)/2

/-- The probability of an event for independent bits at all positions, one with probability `p`.
Only the bits on and above the diagonal are read below. -/
def prob {n : ℕ} (p : ℝ) (S : (Fin n → Fin n → Bool) → Prop) : ℝ :=
  ∑ ω ∈ univ.filter S, ∏ i, ∏ j, if ω i j then p else 1 - p

/-- The symmetric 0/1 matrix read from the bits on and above the diagonal, with zero diagonal
when `hollow` is true. -/
def table {n : ℕ} (hollow : Bool) (ω : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i < j then (if ω i j then 1 else 0) else if j < i then
    (if ω j i then 1 else 0) else if hollow then 0 else if ω i i then 1 else 0

/-- The probability that the rank is `t`, or at most `t`. -/
def rankProb (p : ℝ) (hollow exactRank : Bool) (n t : ℕ) : ℝ :=
  prob p fun ω : Fin n → Fin n → Bool =>
    if exactRank then (table hollow ω).rank = t else (table hollow ω).rank ≤ t

/-- `I_p(n,t)`, the negative logarithm of that probability. -/
def cost (p : ℝ) (hollow exactRank : Bool) (n t : ℕ) : ℝ :=
  -Real.logb 2 (rankProb p hollow exactRank n t)

/-- `log₂ (1/q)` with `q = max(p, 1-p)`. -/
def unit (p : ℝ) : ℝ := Real.logb 2 (1 / max p (1-p))

/-- The sharp binary count in Theorem 1.1. -/
theorem binary_count_unconditional :
    ∃ K : ℝ, ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ K*((n:ℝ)*t/bigT t) := by
  sorry

/-- The bounds for the biased rank probabilities in Theorem 8.1. -/
theorem biased_rate_unconditional (p : ℝ) (p0 : 0 < p) (p1 : p < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      0 < rankProb p hollow exactRank n t ∧
      unit p * (edges n - lead n t) - K*((n:ℝ)*t/bigT t) ≤ cost p hollow exactRank n t ∧
      (p ≤ 1/2 ∨ hollow = false →
        cost p hollow exactRank n t ≤ unit p * (edges n - lead n t) + K*n) ∧
      cost p hollow exactRank n t ≤
        unit p * (edges n - lead n t) + K*(n*√t + (n:ℝ)^2/√t) := by
  sorry

end Paper11
