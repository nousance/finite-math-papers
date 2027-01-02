module

public import Review.DiagonalMomentProof.Moment
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! # The exponential moment of a linear form in a regular table

Companion to Paper 8 (Forbidding loops in a dense regular digraph), display (11) of Section 3.1. A regular table is a binary
m x n matrix with d = δn ones in every row and e = δm ones in every column, chosen uniformly. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalMoment
open Finset
open scoped Classical

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The density δ. -/
def density (n d : ℕ) : ℝ := (d : ℝ) / n

/-- W = H - δJ. -/
def W {m n : ℕ} (d : ℕ) (H : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (if H i j then 1 else 0) - density n d

/-- The expectation of X for a uniform regular table. -/
def mean (m n d e : ℕ) (X : (Fin m → Fin n → Bool) → ℝ) : ℝ :=
  (∑ H : Fin m → Fin n → Bool with Regular d e H, X H) / #{H : Fin m → Fin n → Bool | Regular d e H}

/-- The Frobenius inner product. -/
def inner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- E exp(t ⟨B, W⟩) ≤ exp(2 t^2 |B|^2) with the Frobenius norm. -/
theorem moment {m n d e : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) :
    mean m n d e (fun H => Real.exp (t * inner B (W d H))) ≤ Real.exp (2 * t ^ 2 * inner B B) := by
  have h := _root_.DiagonalMoment.moment (d := d) (e := e) t B
  have a : inner B B = ∑ i, ∑ l, B i l ^ 2 := sum_congr rfl fun i _ => sum_congr rfl fun l _ => (pow_two _).symm
  unfold mean
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (Real.exp_pos _).le ?_
  rw [mul_comm, a]
  exact h

end FiniteMath.Verification.DiagonalMoment
