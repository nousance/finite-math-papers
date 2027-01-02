module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Block
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Review.DiagonalRuleProof.First
public import Review.DiagonalOrdersProof.Bound
public import Review.DiagonalFormalProof.Answer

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

theorem R_eq {A : Type*} [CommRing A] [Algebra ℝ A] {V : Type*} [Fintype V] (B : V → V → A) (j : ℕ) : R B j = _root_.DiagonalFormal.Rj B j := by
  rw [R, _root_.DiagonalFormal.Rj]
  split_ifs
  · rfl
  · refine sum_congr rfl fun h _ => ?_
    simp only [_root_.DiagonalFormal.part, cycles, matchings, indices]

theorem B_eq {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : B T = Matrix.of (_root_.DiagonalExpansion.B (_root_.DiagonalExpansion.blk T)) := by
  rw [← _root_.DiagonalFormal.B_matrix]; rfl

/-- The computation after display (formal): for a symmetric real matrix B the rule for j = 1 gives
-¾ Σ B_aa^2 + ⅓ Σ B_ab^3 + ½ Σ B_aa B_ab B_bb. -/
theorem first_term {V : Type*} [Fintype V] (B : V → V → ℝ) (symm : ∀ a b, B a b = B b a) :
    R B 1 = -(3 / 4) * ∑ a, B a a ^ 2 + 1 / 3 * ∑ a, ∑ b, B a b ^ 3 + 1 / 2 * ∑ a, ∑ b, B a a * B a b * B b b := by
  exact (R_eq B 1).trans (_root_.DiagonalRule.first (Matrix.of B) symm)

/-- Display (excess): for fixed λ > 1 with λ ρ < 1 the sum over k of |[z^k] R_j| λ^k converges and is at most (m / n) (C j / n)^j for
every j ≥ 1, with C depending only on K, ρ and λ. -/
theorem excess (K ρ l : ℝ) (hK : 0 < K) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hl : 1 < l) (hlρ : l * ρ < 1) : ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ), 1 ≤ n →
    ∀ T : Matrix (Fin n) (Fin n) ℝ, Admissible T m K ρ → ∀ j : ℕ, 1 ≤ j →
      Summable (fun k => |coeff k (R (B T) j)| * l ^ k) ∧ ∑' k, |coeff k (R (B T) j)| * l ^ k ≤ m / n * (C * j / n) ^ j := by
  have d0 : 0 < 1 - l * ρ := by linarith
  have c0 : 0 < _root_.DiagonalExpansion.cst K ρ l := by rw [_root_.DiagonalExpansion.cst]; positivity
  refine ⟨82944 * _root_.DiagonalExpansion.cst K ρ l ^ 3, by positivity, fun n m hn T h j hj => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : R (B T) j = _root_.DiagonalFormal.Rj (_root_.DiagonalExpansion.B (_root_.DiagonalExpansion.blk T)) j :=
    (R_eq _ j).trans (by rw [B_eq]; rfl)
  rw [hR]
  obtain ⟨S, hS, hS0⟩ := h.support
  have sub : (univ.filter fun i => ∃ j, T i j ≠ 0) ⊆ S := by
    intro i hi
    by_contra hc
    obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
    exact hj (hS0 i hc j)
  have op : ∀ (U : Matrix (Fin n) (Fin n) ℝ), ‖U‖ ≤ ρ → ∀ x : Fin n → ℝ, ∑ i, (∑ j, U i j * x j) ^ 2 ≤ ρ ^ 2 * ∑ j, x j ^ 2 := by
    intro U hU x
    have := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec U (WithLp.toLp 2 x)) 2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at this
    refine le_trans this (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hU 2) (by positivity))
  have good : _root_.DiagonalExpansion.Good T (min m n) K ρ := by
    refine ⟨hn, min_le_right _ _, hK, hρ, hρ1, ?_, h.entries, h.rows, h.cols, op T h.norm, ?_⟩
    · refine le_min (le_trans (card_le_card ?_) hS) (le_trans (card_le_univ _) (by simp))
      intro i hi; exact sub (by simpa using hi)
    · exact op T.transpose (by
        have := Matrix.l2_opNorm_conjTranspose T
        rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this; rw [this]; exact h.norm)
  have b := _root_.DiagonalOrders.excess good hl.le hlρ j hj
  refine ⟨b.summable' (by linarith), (b.tsum_le (by linarith)).trans ?_⟩
  have : ((min m n : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_left _ _
  gcongr

end FiniteMath.Verification.DiagonalRule
