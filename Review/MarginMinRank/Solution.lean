module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Review.MarginMinRankProof.Period

@[expose] public section

/-! # The least rank and the denominator of the density

Paper 8, Corollary 12.2, both inequalities. A regular table of density p = s / b, in lowest terms, is a
binary m by n table with row sums a = pn and column sums c = pm. The density lies between η and 1 - η,
and η enters in B_* only. -/

noncomputable section
namespace FiniteMath.Verification.MarginMinRank
open Finset
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | X i j = true} = a) ∧ ∀ j, #{i | X i j = true} = c

/-- The smallest rank r_* of a regular table, over the reals. -/
def minRank (m n a c : ℕ) : ℕ :=
  sInf {r | ∃ X : Fin m → Fin n → Bool, Regular a c X ∧
    (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank = r}

/-- The number B_*(M) = 3C + (C + 1) floor(log_2 M) with C = ceil(2 / η). -/
def bufferSize (η : ℝ) (M : ℕ) : ℕ := 3 * ⌈2 / η⌉₊ + (⌈2 / η⌉₊ + 1) * Nat.log 2 M

/-- Corollary 12.2. -/
theorem minRank_bounds {η p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (h1 : η ≤ p) (h2 : p ≤ 1 - η)
    {m n a c s b : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hb : 0 < b) (cop : s.Coprime b) (hp : p = s / b)
    (ha : (a : ℝ) = p * n) (hc : (c : ℝ) = p * m) :
    minRank m n a c ≤ bufferSize η b ∧
      (b : ℝ) ≤ 2 ^ (1 - (minRank m n a c : ℝ)) * √(minRank m n a c) *
        ((minRank m n a c : ℝ) + 1) ^ ((minRank m n a c : ℝ) / 2) := by
  exact ⟨MarginLowRank.Answer.minRank_period hη hη1 h1 h2 hb cop hp ha hc,
    _root_.MarginMinRank.denominator (by linarith) (by linarith) hm hn hb cop hp ha hc⟩

end FiniteMath.Verification.MarginMinRank

#print axioms FiniteMath.Verification.MarginMinRank.minRank_bounds
