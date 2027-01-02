module

public import Review.DiagonalBoundaryProof.Near
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! # The permanent when the spectral norm approaches one

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Lemma B.1. The matrix norm is the operator norm for the
Euclidean norm. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalBoundary
open Finset
open scoped Nat Matrix.Norms.L2Operator

/-- The permanent. -/
def per {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ τ : Equiv.Perm (Fin n), ∏ i, C i (τ i)

/-- P = J / n, all entries 1 / n. -/
def P (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1 / n

/-- Nonnegative entries, all line sums 1. -/
def DoublyStochastic {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ C i j) ∧ (∀ i, ∑ j, C i j = 1) ∧ ∀ j, ∑ i, C i j = 1

/-- Lemma B.1: for doubly stochastic C of order n ≥ 2 with entries at most K / n and ρ = ‖C - P‖,
n^n per(C) / n! ≥ c_K / (1 - ρ^2 + 1 / n)^(1/2) with c_K > 0 depending only on K. -/
theorem near_one (K : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n → ∀ C : Matrix (Fin n) (Fin n) ℝ,
    DoublyStochastic C → (∀ i j, C i j ≤ K / n) →
    0 < 1 - ‖C - P n‖ ^ 2 + 1 / n ∧ c / Real.sqrt (1 - ‖C - P n‖ ^ 2 + 1 / n) ≤ (n : ℝ) ^ n * per C / n ! := by
  rcases le_or_gt K 0 with K0 | K0
  · refine ⟨1, one_pos, fun n hn C hC CK => ?_⟩
    exfalso
    have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have : ∑ j, C ⟨0, by omega⟩ j ≤ ∑ _j : Fin n, (0 : ℝ) :=
      sum_le_sum fun j _ => (CK _ j).trans (div_nonpos_of_nonpos_of_nonneg K0 n0.le)
    rw [hC.2.1] at this
    simp at this
    linarith
  · obtain ⟨c, c0, h⟩ := _root_.DiagonalBoundary.near K0
    exact ⟨c, c0, fun n hn C hC CK => ⟨_root_.DiagonalBoundary.norm_gap (by omega) hC.1 hC.2.1 hC.2.2,
      h n (by omega) C hC.1 hC.2.1 hC.2.2 CK⟩⟩

end FiniteMath.Verification.DiagonalBoundary
