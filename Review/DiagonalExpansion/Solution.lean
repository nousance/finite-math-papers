module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Block
public import Review.DiagonalExpansionProof.Main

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
  obtain ⟨c, c0, hc⟩ := _root_.DiagonalExpansion.main_pos hK hρ hρ1
  refine ⟨c, c0, ?_⟩
  intro n m hn T h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have eN : normalized T 1 = _root_.DiagonalExpansion.pf T := by
    rw [normalized, per, _root_.DiagonalExpansion.pf]; simp
  have eG : G T = _root_.DiagonalExpansion.Gf T := rfl
  have eB : B T = _root_.DiagonalExpansion.Bf T := rfl
  have eR : _root_.DiagonalExpansion.Rf (B T) = -(3 / 4) * ∑ i, B T i i ^ 2 + 1 / 3 * ∑ i, ∑ j, B T i j ^ 3 +
      1 / 2 * ∑ i, ∑ j, B T i i * B T i j * B T j j := rfl
  obtain ⟨S, hS, hS0⟩ := h.support
  classical
  have sub : (univ.filter fun i => ∃ j, T i j ≠ 0) ⊆ S := by
    intro i hi
    by_contra hc
    obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
    exact hj (hS0 i hc j)
  have key : ∀ m' : ℕ, 1 ≤ m' → m' ≤ n → #S ≤ m' → |normalized T 1 / G T 1 - (1 + deriv (deriv (G T)) 1 / (2 * n * G T 1) - 3 / 4 * ∑ i, B T i i ^ 2 +
        1 / 3 * ∑ i, ∑ j, B T i j ^ 3 + 1 / 2 * ∑ i, ∑ j, B T i i * B T i j * B T j j)| ≤ c * m' / n ^ 3 := by
    intro m' h1 h2 h3
    have op : ∀ (U : Matrix (Fin n) (Fin n) ℝ), ‖U‖ ≤ ρ → ∀ x : Fin n → ℝ, ∑ i, (∑ j, U i j * x j) ^ 2 ≤ ρ ^ 2 * ∑ j, x j ^ 2 := by
      intro U hU x
      have := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec U (WithLp.toLp 2 x)) 2
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at this
      refine le_trans this (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hU 2) (by positivity))
    have good : _root_.DiagonalExpansion.Good T m' K ρ := by
      refine ⟨hn, h2, hK, hρ, hρ1, ?_, h.entries, h.rows, h.cols, op T h.norm, ?_⟩
      · refine le_trans (card_le_card ?_) h3
        intro i hi; exact sub (by simpa using hi)
      · exact op T.transpose (by
          have := Matrix.l2_opNorm_conjTranspose T
          rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this; rw [this]; exact h.norm)
    obtain ⟨b1, b2⟩ := hc n m' T h1 good
    rw [← eN, ← eG, ← eB, eR] at b1
    rw [← eG] at b2
    have g0 : 0 < G T 1 := by linarith
    set X := normalized T 1 - G T 1 * (1 + (-(3 / 4) * ∑ i, B T i i ^ 2 + 1 / 3 * ∑ i, ∑ j, B T i j ^ 3 +
      1 / 2 * ∑ i, ∑ j, B T i i * B T i j * B T j j)) - deriv (deriv (G T)) 1 / (2 * n) with hX
    have e : normalized T 1 / G T 1 - (1 + deriv (deriv (G T)) 1 / (2 * n * G T 1) - 3 / 4 * ∑ i, B T i i ^ 2 +
        1 / 3 * ∑ i, ∑ j, B T i j ^ 3 + 1 / 2 * ∑ i, ∑ j, B T i i * B T i j * B T j j) = X / G T 1 := by
      rw [hX]; field_simp; ring
    rw [e, abs_div, abs_of_pos g0]
    exact (div_le_self (abs_nonneg _) b2).trans b1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have T0 : T = 0 := by
      ext i j
      exact hS0 i (by rw [card_eq_zero.mp (Nat.le_zero.mp hS)]; exact notMem_empty i) j
    subst T0
    have a1 : normalized (0 : Matrix (Fin n) (Fin n) ℝ) 1 = 1 := by
      rw [normalized, per]
      have : ((n : ℝ) ^ n) ≠ 0 := by positivity
      simp [Fintype.card_perm]
      field_simp
    have a2 : G (0 : Matrix (Fin n) (Fin n) ℝ) = fun _ => 1 := by funext z; simp [G]
    have a3 : B (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [B, Q]
    rw [a1, a2, a3]; simp
  · refine (key (min m n) (by omega) (min_le_right _ _) (le_min hS (by simpa using card_le_univ S))).trans ?_
    have : ((min m n : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_left _ _
    gcongr

end FiniteMath.Verification.DiagonalExpansion
