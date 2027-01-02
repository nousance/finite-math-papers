module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! # The tables of least rank

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Section 4.1, the two sentences after Proposition 4.1.
When q = 1/δ is integral, the tables made of disjoint complete bipartite blocks are precisely the rank-q tables.
At half density in a square a uniform column permutation of a rank-two table gives a prescribed diagonal with probability
1 / binom(n, n/2). -/

noncomputable section
namespace FiniteMath.Verification.DiagonalRank
open Finset
open scoped Nat Classical

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The rank over the reals. -/
def rank {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ := (Matrix.of fun i j => if H i j then (1 : ℝ) else 0).rank

/-- Disjoint complete bipartite blocks of e rows and d columns each, the blocks being numbered. -/
def Blocks {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  ∃ (q : ℕ) (ρ : Fin m → Fin q) (κ : Fin n → Fin q),
    (∀ b, #{i | ρ i = b} = e) ∧ (∀ b, #{j | κ j = b} = d) ∧ ∀ i j, H i j = true ↔ ρ i = κ j

/-- The block tables are the tables of rank q = n/d. -/
theorem rank_blocks {m n d e q : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hq : q * d = n) (H : Fin m → Fin n → Bool)
    (h : Regular d e H) : rank H = q ↔ Blocks d e H := by
  sorry

/-- Rank two in a square at half density. -/
theorem half_density {k : ℕ} (hk : 1 ≤ k) (H : Fin (2 * k) → Fin (2 * k) → Bool) (h : Regular k k H) (r : rank H = 2) :
    (#{τ : Equiv.Perm (Fin (2 * k)) | ∀ i, H i (τ i) = true} : ℝ) / (2 * k)! = 1 / (2 * k).choose k := by
  sorry

end FiniteMath.Verification.DiagonalRank
