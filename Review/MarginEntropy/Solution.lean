module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.MarginEntropyProof.Thick

@[expose] public section

/-! # Counting tables of proportional rank

Paper 8, Theorem 11.1. H(p) is the binary entropy in natural logarithms. -/

noncomputable section
namespace FiniteMath.Verification.MarginEntropy
open Finset
open scoped Classical

/-- E_p(A), the total deviation of the row sums from pn and of the column sums from pm. -/
def deviation {m n : ℕ} (p : ℝ) (A : Fin m → Fin n → Bool) : ℝ :=
  ∑ i, |(#{j | A i j = true} : ℝ) - p * n| + ∑ j, |(#{i | A i j = true} : ℝ) - p * m|

/-- The rank of a binary table over the reals. -/
def rank {m n : ℕ} (A : Fin m → Fin n → Bool) : ℕ :=
  (Matrix.of fun i j => if A i j then (1 : ℝ) else 0).rank

/-- Theorem 11.1. For every ε there are ν and m₀, depending on η and ε only, which serve
all p, n and r₀. -/
theorem entropy {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hε : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ m₀ : ℕ, ∀ m n : ℕ, m₀ ≤ m → m ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∀ r₀ : ℕ, r₀ ≤ m →
        (#{A : Fin m → Fin n → Bool | deviation p A ≤ ν * m * n ∧ rank A ≤ r₀} : ℝ) ≤
          Real.exp (n * r₀ * Real.binEntropy p + ε * m * n) := by
  obtain ⟨ν, h0, m₀, h⟩ := _root_.MarginEntropy.entropy hη hη1 hε
  exact ⟨ν, h0, m₀, fun m n hm mn p p1 p2 r₀ _ => h m n hm mn p p1 p2 r₀⟩

end FiniteMath.Verification.MarginEntropy
