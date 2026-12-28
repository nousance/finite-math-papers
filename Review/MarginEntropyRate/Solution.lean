module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.MarginEntropyProof.Rate

@[expose] public section

/-! # The rate theorem at proportional deficiency, upper bound

Paper 8, Section 11, the paragraph after Theorem 11.1: the upper bound of Theorem 1.1
when k is at least a fixed fraction c₁ of m. For a regular m by n table of density p,
a = pn, c = pm, and N = binom(n, a). -/

noncomputable section
namespace FiniteMath.Verification.MarginEntropyRate
open Finset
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

/-- The cutoff m₀ depends on η, ε and c₁ only. -/
theorem rate_large {η ε c₁ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) (hc : 0 < c₁) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → ∀ k : ℕ, 1 ≤ k → k ≤ m → c₁ * m ≤ k →
        pr m n a c (fun Y => k ≤ deficiency Y) ≤ (n.choose a : ℝ) ^ (-((1 - ε) * k)) := by
  exact MarginEntropy.rate_large hη hη1 hε hc

end FiniteMath.Verification.MarginEntropyRate
