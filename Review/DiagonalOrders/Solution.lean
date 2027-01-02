module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Review.DiagonalOrdersProof.Main
public import Review.DiagonalOrdersProof.Poly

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

theorem R_eq {A : Type*} [CommRing A] [Algebra ℝ A] {V : Type*} [Fintype V] (B : V → V → A) (j : ℕ) : R B j = _root_.DiagonalFormal.Rj B j := by
  rw [R, _root_.DiagonalFormal.Rj]
  split_ifs
  · rfl
  · refine sum_congr rfl fun h _ => ?_
    simp only [_root_.DiagonalFormal.part, cycles, matchings, indices]

/-- The polynomials H_i exist, are unique and have degree at most 2 i. -/
theorem exists_unique_H : ∃ H, IsH H ∧ (∀ i, (H i).natDegree ≤ 2 * i) ∧ ∀ H', IsH H' → H' = H := by
  choose H h1 h2 using _root_.DiagonalOrders.exists_H
  exact ⟨H, h2, h1, fun H' h => funext fun i => _root_.DiagonalOrders.unique_H fun k => (h i k).trans (h2 i k).symm⟩

/-- Theorem A.1, display (all-orders): for fixed l the normalized permanent is the sum over i + j ≤ l of n^(-i) (H_i(D) (G R_j))(1)
up to C m / n^(l+2), with C depending only on K, ρ and l. -/
theorem all_orders (K ρ : ℝ) (hK : 0 < K) (hρ : 0 < ρ) (hρ1 : ρ < 1) (H : ℕ → Polynomial ℝ) (hH : IsH H) (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ), 1 ≤ n → ∀ T : Matrix (Fin n) (Fin n) ℝ, Admissible T m K ρ →
      |normalized T 1 - ∑ i ∈ range (l + 1), ∑ j ∈ range (l + 1 - i), 1 / (n : ℝ) ^ i * atOne (H i) (fun z => G T z * R (B T z) j)| ≤
        C * m / (n : ℝ) ^ (l + 2) := by
  obtain ⟨c, hc0, hc⟩ := _root_.DiagonalOrders.main_pos hK hρ hρ1 H hH l
  refine ⟨c, hc0, fun n m hn T h => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have eN : normalized T 1 = _root_.DiagonalExpansion.pf T := by
    simp only [normalized, per, _root_.DiagonalExpansion.pf, one_smul, Matrix.add_apply, Matrix.of_apply]
  have eS : ∑ i ∈ range (l + 1), ∑ j ∈ range (l + 1 - i), 1 / (n : ℝ) ^ i * atOne (H i) (fun z => G T z * R (B T z) j) =
      ∑ j ∈ range (l + 1), ∑ i ∈ range (l + 1 - j), 1 / (n : ℝ) ^ i * _root_.DiagonalOrders.opv (H i)
        (fun z => _root_.DiagonalExpansion.Gf T z * _root_.DiagonalFormal.Rj (_root_.DiagonalOrders.Bz T z) j) := by
    rw [sum_comm' (t' := range (l + 1)) (s' := fun j => range (l + 1 - j)) (fun i j => by simp only [mem_range]; omega)]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    have : (fun z => G T z * R (B T z) j) = fun z => _root_.DiagonalExpansion.Gf T z * _root_.DiagonalFormal.Rj (_root_.DiagonalOrders.Bz T z) j := by
      funext z; exact congrArg (G T z * ·) (R_eq (B T z) j)
    rw [this]; rfl
  rw [eN, eS]
  obtain ⟨S, hS, hS0⟩ := h.support
  have sub : (univ.filter fun i => ∃ j, T i j ≠ 0) ⊆ S := by
    intro i hi
    by_contra hc
    obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
    exact hj (hS0 i hc j)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have T0 : T = 0 := by
      ext i j
      exact hS0 i (by rw [card_eq_zero.mp (Nat.le_zero.mp hS)]; exact notMem_empty i) j
    subst T0
    have a1 : _root_.DiagonalExpansion.pf (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [_root_.DiagonalExpansion.pf]
      have : ((n : ℝ) ^ n) ≠ 0 := by positivity
      simp [Fintype.card_perm]
      field_simp
    rw [a1, _root_.DiagonalOrders.zero_case H hH l]; simp
  · have op : ∀ (U : Matrix (Fin n) (Fin n) ℝ), ‖U‖ ≤ ρ → ∀ x : Fin n → ℝ, ∑ i, (∑ j, U i j * x j) ^ 2 ≤ ρ ^ 2 * ∑ j, x j ^ 2 := by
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
    refine (hc n (min m n) T (le_min hm hn) good).trans ?_
    have : ((min m n : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_left _ _
    gcongr

end FiniteMath.Verification.DiagonalOrders
