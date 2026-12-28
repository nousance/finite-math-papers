module

public import Review.LostBothProof.Count
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# The number of points of a staircase grid
-/

noncomputable section
open Finset
namespace FiniteMath.Verification.LostRandomCount

/-- The set X(n) of the vectors q of nonnegative integers with
q₁ + ... + q_r + max q_i ≤ n - 1. -/
def X (r n : ℕ) : Set (Fin r → ℕ) := {q | ∑ i, q i + univ.sup q + 1 ≤ n}

/-- |X(n)| = n^r/(r+1)! + O(n^(r-1)). -/
theorem count {r : ℕ} (hr : 1 ≤ r) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(Nat.card (X r n) : ℝ) - (n:ℝ)^r / (r+1).factorial| ≤ C * (n:ℝ)^(r-1) :=
  LostBoth.stair_count hr

end FiniteMath.Verification.LostRandomCount
