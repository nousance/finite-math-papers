module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Singular regular digraphs

Paper 8, the exponential rate in Corollary 1.2. We obtain an o(n) error in the logarithm.
A d-regular digraph on n labelled vertices has a binary adjacency matrix with d ones per row and column.
Diagonal ones are loops. The cutoff n₀ depends only on η and ε. For digraphs without loops the
proof uses the bounds for the number of perfect matchings of a regular bipartite graph. They are proved too
(Review.MarginLoopsFull), so nothing is assumed. -/

noncomputable section
namespace FiniteMath.Verification.MarginDigraphFull
open Finset
open scoped Nat Classical

/-- All rows and all columns have d ones. -/
def Regular {n : ℕ} (d : ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i, #{j | A i j = true} = d) ∧ ∀ j, #{i | A i j = true} = d

/-- There are no loops. -/
def Loopless {n : ℕ} (A : Fin n → Fin n → Bool) : Prop := ∀ i, A i i = false

/-- The adjacency matrix is singular over the reals. -/
def Singular {n : ℕ} (A : Fin n → Fin n → Bool) : Prop :=
  (Matrix.of fun i j => if A i j then (1 : ℝ) else 0).det = 0

/-- The probability that a uniform d-regular digraph on n vertices is singular, loops allowed. -/
def singularLoops (n d : ℕ) : ℝ :=
  (#{A : Fin n → Fin n → Bool | Regular d A ∧ Singular A} : ℝ) / #{A : Fin n → Fin n → Bool | Regular d A}

/-- The probability that a uniform d-regular digraph on n vertices without loops is singular. -/
def singularLoopless (n d : ℕ) : ℝ :=
  (#{A : Fin n → Fin n → Bool | (Regular d A ∧ Loopless A) ∧ Singular A} : ℝ) /
    #{A : Fin n → Fin n → Bool | Regular d A ∧ Loopless A}

/-- Exponential rate in Corollary 1.2 with loops allowed. -/
theorem loops_allowed {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → (d : ℝ) ≤ (1 - η) * n →
      (n.choose d : ℝ) ^ (-(1 + ε)) ≤ singularLoops n d ∧ singularLoops n d ≤ (n.choose d : ℝ) ^ (-(1 - ε)) := by
  sorry

/-- Exponential rate in Corollary 1.2 with loops forbidden. -/
theorem loops_forbidden {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n d : ℕ, n₀ ≤ n → η * n ≤ d → (d : ℝ) ≤ (1 - η) * n →
      (n.choose d : ℝ) ^ (-(1 + ε)) ≤ singularLoopless n d ∧
        singularLoopless n d ≤ (n.choose d : ℝ) ^ (-(1 - ε)) := by
  sorry

end FiniteMath.Verification.MarginDigraphFull
