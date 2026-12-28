module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.MarginLowerProof.Upper
public import Review.MarginLowerProof.HalfRank

@[expose] public section

/-! # The exact exponential rate of a rank deficiency

Paper 8, Theorem 1.1 with its last sentence on r_*. A regular table of density p is a
binary m by n table with row sums a = pn and column sums c = pm, and pr is the uniform
law on these tables. The rows may be fewer than the columns. The cutoff m₀ depends on η and ε
only, so the bounds hold for all densities and all attainable k at once. -/

noncomputable section
namespace FiniteMath.Verification.MarginRate
open Finset
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | X i j = true} = a) ∧ ∀ j, #{i | X i j = true} = c

/-- The rank over the reals. -/
def rank {m n : ℕ} (X : Fin m → Fin n → Bool) : ℕ :=
  (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank

/-- The rank deficiency D = m - rk X. -/
def deficiency {m n : ℕ} (X : Fin m → Fin n → Bool) : ℕ := m - rank X

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{X : Fin m → Fin n → Bool | Regular a c X ∧ E X} : ℝ) /
    #{X : Fin m → Fin n → Bool | Regular a c X}

/-- The smallest attainable rank r_*. -/
def minRank (m n a c : ℕ) : ℕ :=
  sInf {r | ∃ X : Fin m → Fin n → Bool, Regular a c X ∧ rank X = r}

/-- Theorem 1.1. -/
theorem rate {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m →
        ∀ k : ℕ, 1 ≤ k → k ≤ m - minRank m n a c →
          (n.choose a : ℝ) ^ (-((1 + ε) * k)) ≤ pr m n a c (fun X => deficiency X = k) ∧
          pr m n a c (fun X => deficiency X = k) ≤ pr m n a c (fun X => k ≤ deficiency X) ∧
          pr m n a c (fun X => k ≤ deficiency X) ≤ (n.choose a : ℝ) ^ (-((1 - ε) * k)) := by
  have up := _root_.MarginLower.upper_rate hη hη1
  obtain ⟨m₁, h1⟩ := _root_.MarginLower.exact_small hη hη1 hε up
  obtain ⟨m₂, h2⟩ := up ε hε
  refine ⟨max m₁ m₂, fun m n hm hmn p p1 p2 a c ha hc k k1 hk => ⟨?_, ?_, ?_⟩⟩
  · exact h1 m n (by omega) hmn p p1 p2 a c ha hc k k1 hk
  · unfold pr
    gcongr with X hX
    exact fun h => h.ge
  · exact h2 m n (by omega) hmn p p1 p2 a c ha hc k k1 hk

/-- The smallest rank is at most logarithmic in m. -/
theorem minRank_log {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ C : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ a c : ℕ, (a : ℝ) = p * n → (c : ℝ) = p * m → (minRank m n a c : ℝ) ≤ C * Real.log m := by
  exact _root_.MarginLower.minRank_growth hη hη1

/-- The smallest rank at density one half. -/
theorem minRank_half {m n a c : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (ha : (a : ℝ) = 1 / 2 * n)
    (hc : (c : ℝ) = 1 / 2 * m) : minRank m n a c = 2 := by
  exact _root_.MarginLower.minRank_half hm hmn ha hc

end FiniteMath.Verification.MarginRate

#print axioms FiniteMath.Verification.MarginRate.rate
