module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Real.Basic

@[expose] public section

/-! # The coefficients of a permanent through cycles and matchings

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Appendix A, display (formal). For a real n x n matrix T with
zero line sums the coefficients of 𝒫(z) = n^n per(J / n + z T) / n! are those of G(z) Σ R_j(z), up to the factor n^k / (n)_k.
Here G(z) = det(1 - z^2 T T^t)^(-1/2), and R_j is a finite sum over permutations and perfect matchings of the ends of p paths.
All functions of z are formal power series; X stands for z. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalFormal
open Finset PowerSeries
open scoped Nat Classical

/-- A real matrix as a matrix of constant power series. -/
def const {V W : Type*} (T : Matrix V W ℝ) : Matrix V W (PowerSeries ℝ) := Matrix.of fun i j => C (T i j)

/-- The permanent. -/
def per {n : ℕ} (M : Matrix (Fin n) (Fin n) (PowerSeries ℝ)) : PowerSeries ℝ := ∑ τ : Equiv.Perm (Fin n), ∏ i, M i (τ i)

/-- 𝒫(z) = n^n per(P + z T) / n! with P = J / n. -/
def normalized {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : PowerSeries ℝ :=
  C ((n : ℝ) ^ n / n !) * per (const (Matrix.of fun _ _ => 1 / (n : ℝ)) + (X : PowerSeries ℝ) • const T)

/-- G is the series of det(1 - z^2 T T^t)^(-1/2) with G(0) = 1. -/
def IsG {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (G : PowerSeries ℝ) : Prop :=
  constantCoeff G = 1 ∧ G ^ 2 * (1 - (X : PowerSeries ℝ) ^ 2 • const (T * T.transpose)).det = 1

/-- The symmetric matrix Q with blocks 0, T, T^t, 0. The first n indices stand for rows, the others for columns. -/
def Q {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 T T.transpose 0

/-- B(z) = z Q (1 + z Q)^(-1). -/
def B {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (PowerSeries ℝ) :=
  ((X : PowerSeries ℝ) • const (Q T)) * (1 + (X : PowerSeries ℝ) • const (Q T))⁻¹

/-- The permutations of the 2p path ends with exactly h cycles in total, each of length at least three. The parts of the partition
of a permutation are its cycle lengths, with a one for each fixed point. -/
def cycles (p h : ℕ) : Finset (Equiv.Perm (Fin (2 * p))) :=
  univ.filter fun π => π.partition.parts.card = h ∧ ∀ a ∈ π.partition.parts, 3 ≤ a

/-- The perfect matchings of the ends: μ(u) is the partner of u. -/
def matchings (p : ℕ) : Finset (Equiv.Perm (Fin (2 * p))) := univ.filter fun μ => ∀ u, μ u ≠ u ∧ μ (μ u) = u

/-- An index in V for each cycle of π, written as the function i(u) = index of the cycle containing the end u. -/
def indices (V : Type*) [Fintype V] {p : ℕ} (π : Equiv.Perm (Fin (2 * p))) : Finset (Fin (2 * p) → V) :=
  univ.filter fun i => ∀ u, i (π u) = i u

/-- The rule: R_0 = 1, and for j ≥ 1 the sum over h = 1, ..., 2j with p = h + j of (-1)^h / (2p)! times the sum over permutations,
matchings and indices of the product of B(i(u), i(w)) over the pairs u, w of the matching. -/
def R {A : Type*} [CommRing A] [Algebra ℝ A] {V : Type*} [Fintype V] (B : V → V → A) (j : ℕ) : A :=
  if j = 0 then 1 else ∑ h ∈ Icc 1 (2 * j), ((-1) ^ h / (2 * (h + j))! : ℝ) •
    ∑ π ∈ cycles (h + j) h, ∑ μ ∈ matchings (h + j), ∑ i ∈ indices V π, ∏ u ∈ univ.filter (fun u => u < μ u), B (i u) (i (μ u))

/-- The series G exists and is unique. -/
theorem exists_unique_G {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : ∃! G, IsG T G := by
  sorry

/-- Display (formal): for 0 ≤ k ≤ n the coefficient of z^k in 𝒫 is n^k / (n)_k times that of G (R_0 + ... + R_k). -/
theorem formal_identity {n : ℕ} (hn : 1 ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) (rows : ∀ i, ∑ j, T i j = 0) (cols : ∀ j, ∑ i, T i j = 0)
    (G : PowerSeries ℝ) (hG : IsG T G) (k : ℕ) (hk : k ≤ n) :
    coeff k (normalized T) = (n : ℝ) ^ k / n.descFactorial k * coeff k (G * ∑ j ∈ range (k + 1), R (B T) j) := by
  sorry

end FiniteMath.Verification.DiagonalFormal
