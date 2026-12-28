module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Review.MarginLowerProof.Forced

@[expose] public section

/-! # The lower bounds in the rate theorem

Paper 8, lower bounds of Theorem 1.1 (Sections 8 and 12). For a regular m by n table of
density p between η and 1 - η, a = pn, c = pm, and N = binom(n, a). The cutoff
depends on η and ε only. The bound for exactly k is given for k ≥ (log m)²; for
smaller k the paper combines the tail with the upper bound of the theorem. -/

noncomputable section
namespace FiniteMath.Verification.MarginLower
open Finset Matrix
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (Y : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | Y i j = true} = a) ∧ ∀ j, #{i | Y i j = true} = c

/-- The deficiency m - rk Y, with the rank over the reals. -/
def deficiency {m n : ℕ} (Y : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0).rank

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{Y : Fin m → Fin n → Bool | Regular a c Y ∧ E Y} : ℝ) /
    #{Y : Fin m → Fin n → Bool | Regular a c Y}

/-- The smallest rank of a regular table. -/
def minRank (m n a c : ℕ) : ℕ :=
  sInf {r | ∃ Y : Fin m → Fin n → Bool, Regular a c Y ∧
    (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0).rank = r}

/-- At least k, in the whole attainable range. -/
theorem tail_lower {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ k : ℕ, 1 ≤ k → k ≤ m - minRank m n a c →
          (n.choose a : ℝ) ^ (-((1 + ε) * k)) ≤ pr m n a c (fun Y => k ≤ deficiency Y) := by
  exact _root_.MarginLower.tail_all hη hη1 hε

/-- Exactly k, beyond the square of the logarithm. -/
theorem exact_lower {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ k : ℕ, k ≤ m - minRank m n a c → Real.log m ^ 2 ≤ k →
          (n.choose a : ℝ) ^ (-((1 + ε) * k)) ≤ pr m n a c (fun Y => deficiency Y = k) := by
  exact _root_.MarginLower.exact_large hη hη1 hε

end FiniteMath.Verification.MarginLower
