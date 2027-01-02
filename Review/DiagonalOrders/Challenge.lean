module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

/-! # The expansion of a permanent with an error after each order

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Theorem A.1, last sentence, that is display (all-orders). For a
real n x n matrix T with zero line sums, entries at most K / n, at most m nonzero rows and operator norm at most ρ < 1, the
normalized permanent 𝒫(1) of J / n + T is the sum over i + j ≤ l of n^(-i) (H_i(D) (G R_j))(1), up to O(m / n^(l+2)). Here
G(z) = det(1 - z^2 T T^t)^(-1/2), D = z d/dz, and R_j is the paper's finite sum over permutations and perfect matchings. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalOrders
open Finset
open scoped Nat Classical Matrix.Norms.L2Operator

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

/-- B(z) = z Q (1 + z Q)^(-1). -/
def B {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (z • Q T) * (1 + z • Q T)⁻¹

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

/-- H_i is the polynomial with H_i(k) = [x^i] ∏_{t < k} (1 - t x)^(-1) for every natural number k. -/
def IsH (H : ℕ → Polynomial ℝ) : Prop :=
  ∀ i k : ℕ, (H i).eval (k : ℝ) = PowerSeries.coeff i (∏ t ∈ range k, (1 - PowerSeries.C (t : ℝ) * PowerSeries.X)⁻¹)

/-- D = z d/dz. -/
def D (f : ℝ → ℝ) (z : ℝ) : ℝ := z * deriv f z

/-- The value at 1 of p(D) f for a polynomial p. The operator acts before the evaluation. -/
def atOne (p : Polynomial ℝ) (f : ℝ → ℝ) : ℝ := p.sum fun a c => c * D^[a] f 1

/-- The hypotheses: zero line sums, at most m nonzero rows, |T_ij| ≤ K / n and |T| ≤ ρ in operator norm. -/
structure Admissible {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (K ρ : ℝ) : Prop where
  rows : ∀ i, ∑ j, T i j = 0
  cols : ∀ j, ∑ i, T i j = 0
  support : ∃ S : Finset (Fin n), #S ≤ m ∧ ∀ i ∉ S, ∀ j, T i j = 0
  entries : ∀ i j, |T i j| ≤ K / n
  norm : ‖T‖ ≤ ρ

/-- The polynomials H_i exist, are unique and have degree at most 2 i. -/
theorem exists_unique_H : ∃ H, IsH H ∧ (∀ i, (H i).natDegree ≤ 2 * i) ∧ ∀ H', IsH H' → H' = H := by
  sorry

/-- Theorem A.1, display (all-orders): for fixed l the normalized permanent is the sum over i + j ≤ l of n^(-i) (H_i(D) (G R_j))(1)
up to C m / n^(l+2), with C depending only on K, ρ and l. -/
theorem all_orders (K ρ : ℝ) (hK : 0 < K) (hρ : 0 < ρ) (hρ1 : ρ < 1) (H : ℕ → Polynomial ℝ) (hH : IsH H) (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ), 1 ≤ n → ∀ T : Matrix (Fin n) (Fin n) ℝ, Admissible T m K ρ →
      |normalized T 1 - ∑ i ∈ range (l + 1), ∑ j ∈ range (l + 1 - i), 1 / (n : ℝ) ^ i * atOne (H i) (fun z => G T z * R (B T z) j)| ≤
        C * m / (n : ℝ) ^ (l + 2) := by
  sorry

end FiniteMath.Verification.DiagonalOrders
