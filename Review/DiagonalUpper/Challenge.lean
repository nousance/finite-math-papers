module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! # Tables with the most diagonals

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Proposition 4.1. A regular table is a binary m x n
matrix with d = δn ones in every row and e = δm ones in every column, so 1/δ = n/d. (d)_e is the falling factorial.
The paper's words "after permutation" are expressed by labels: row i and column j get a block number, every number is
used by e rows and d columns, and the ones are the pairs with equal numbers. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalUpper
open Finset
open scoped Nat Classical

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The number of injections that choose a one in each row. -/
def inj {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ :=
  #{f : Fin m → Fin n | Function.Injective f ∧ ∀ i, H i (f i) = true}

/-- Disjoint complete bipartite blocks of e rows and d columns each. -/
def Blocks {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  ∃ (q : ℕ) (ρ : Fin m → Fin q) (κ : Fin n → Fin q),
    (∀ b, #{i | ρ i = b} = e) ∧ (∀ b, #{j | κ j = b} = d) ∧ ∀ i j, H i j = true ↔ ρ i = κ j

/-- The bound. -/
theorem upper {m n d e : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H) :
    (inj H : ℝ) ≤ (d.descFactorial e : ℝ) ^ ((n : ℝ) / d) := by
  sorry

/-- The case of equality. -/
theorem equality {m n d e : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H) :
    (inj H : ℝ) = (d.descFactorial e : ℝ) ^ ((n : ℝ) / d) ↔ Blocks d e H := by
  sorry

/-- Equality requires that 1/δ = n/d is an integer. -/
theorem equality_integral {m n d e : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H)
    (eq : (inj H : ℝ) = (d.descFactorial e : ℝ) ^ ((n : ℝ) / d)) : d ∣ n := by
  sorry

end FiniteMath.Verification.DiagonalUpper
