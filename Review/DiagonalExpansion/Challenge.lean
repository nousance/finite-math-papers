module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-! # The expansion of a permanent with its first correction

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Theorem A.1, display (first-corr). For a real n x n matrix T
with zero line sums, entries at most K / n, at most m nonzero rows and operator norm at most ρ < 1, the normalized permanent
of J / n + T is compared with det(1 - T T^t)^(-1/2) up to a relative error O(m / n^3). -/

noncomputable section
namespace FiniteMath.Verification.DiagonalExpansion
open Finset
open scoped Nat Matrix.Norms.L2Operator

/-- The permanent. -/
def per {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ τ : Equiv.Perm (Fin n), ∏ i, C i (τ i)

/-- 𝒫(z) = n^n per(P + z T) / n! with P = J / n. -/
def normalized {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  (n : ℝ) ^ n / n ! * per (Matrix.of (fun _ _ => 1 / (n : ℝ)) + z • T)

/-- G(z) = det(1 - z^2 T T^t)^(-1/2). -/
def G {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ := (1 - z ^ 2 • (T * T.transpose)).det ^ (-(1 / 2) : ℝ)

/-- The symmetric matrix Q with blocks 0, T, T^t, 0. The first n indices stand for rows, the others for columns. -/
def Q {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 T T.transpose 0

/-- B = B(1) with B(z) = z Q (1 + z Q)^(-1). -/
def B {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Q T * (1 + Q T)⁻¹

/-- The hypotheses: zero line sums, at most m nonzero rows, |T_ij| ≤ K / n and |T| ≤ ρ in operator norm. -/
structure Admissible {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (K ρ : ℝ) : Prop where
  rows : ∀ i, ∑ j, T i j = 0
  cols : ∀ j, ∑ i, T i j = 0
  support : ∃ S : Finset (Fin n), #S ≤ m ∧ ∀ i ∉ S, ∀ j, T i j = 0
  entries : ∀ i j, |T i j| ≤ K / n
  norm : ‖T‖ ≤ ρ

/-- Theorem A.1, first correction: with β_i = B_ii and a constant C that depends only on K and ρ,
𝒫(1) / G(1) = 1 + G''(1) / (2 n G(1)) - ¾ Σ β_i^2 + ⅓ Σ B_ij^3 + ½ β^t B β + error, |error| ≤ C m / n^3. -/
theorem first_correction (K ρ : ℝ) (hK : 0 < K) (hρ : 0 < ρ) (hρ1 : ρ < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ), 1 ≤ n →
    ∀ T : Matrix (Fin n) (Fin n) ℝ, Admissible T m K ρ →
      |normalized T 1 / G T 1 - (1 + deriv (deriv (G T)) 1 / (2 * n * G T 1) - 3 / 4 * ∑ i, B T i i ^ 2 +
        1 / 3 * ∑ i, ∑ j, B T i j ^ 3 + 1 / 2 * ∑ i, ∑ j, B T i i * B T i j * B T j j)| ≤ C * m / n ^ 3 := by
  sorry

end FiniteMath.Verification.DiagonalExpansion
