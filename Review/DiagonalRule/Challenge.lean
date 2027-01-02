module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Block
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! # The size of the terms R_j and the first of them

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Appendix A. The finite rule for R_j gives for j = 1 the three
sums of display (first-corr), and R_j has norm at most (m / n) (C j / n)^j, which is display (excess). -/

noncomputable section
namespace FiniteMath.Verification.DiagonalRule
open Finset PowerSeries
open scoped Nat Classical Matrix.Norms.L2Operator

/-- A real matrix as a matrix of constant power series. -/
def const {V W : Type*} (T : Matrix V W ℝ) : Matrix V W (PowerSeries ℝ) := Matrix.of fun i j => C (T i j)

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

/-- The hypotheses: zero line sums, at most m nonzero rows, |T_ij| ≤ K / n and |T| ≤ ρ in operator norm. -/
structure Admissible {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (K ρ : ℝ) : Prop where
  rows : ∀ i, ∑ j, T i j = 0
  cols : ∀ j, ∑ i, T i j = 0
  support : ∃ S : Finset (Fin n), #S ≤ m ∧ ∀ i ∉ S, ∀ j, T i j = 0
  entries : ∀ i j, |T i j| ≤ K / n
  norm : ‖T‖ ≤ ρ

/-- The computation after display (formal): for a symmetric real matrix B the rule for j = 1 gives
-¾ Σ B_aa^2 + ⅓ Σ B_ab^3 + ½ Σ B_aa B_ab B_bb. -/
theorem first_term {V : Type*} [Fintype V] (B : V → V → ℝ) (symm : ∀ a b, B a b = B b a) :
    R B 1 = -(3 / 4) * ∑ a, B a a ^ 2 + 1 / 3 * ∑ a, ∑ b, B a b ^ 3 + 1 / 2 * ∑ a, ∑ b, B a a * B a b * B b b := by
  sorry

/-- Display (excess): for fixed λ > 1 with λ ρ < 1 the sum over k of |[z^k] R_j| λ^k converges and is at most (m / n) (C j / n)^j for
every j ≥ 1, with C depending only on K, ρ and λ. -/
theorem excess (K ρ l : ℝ) (hK : 0 < K) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hl : 1 < l) (hlρ : l * ρ < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ), 1 ≤ n →
    ∀ T : Matrix (Fin n) (Fin n) ℝ, Admissible T m K ρ → ∀ j : ℕ, 1 ≤ j →
      Summable (fun k => |coeff k (R (B T) j)| * l ^ k) ∧ ∑' k, |coeff k (R (B T) j)| * l ^ k ≤ m / n * (C * j / n) ^ j := by
  sorry

end FiniteMath.Verification.DiagonalRule
