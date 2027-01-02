module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Review.BallsBalanceProof.Alphabets

@[expose] public section

/-! # The cost of balancing

Companion to Paper 8, The largest rank balls in regular binary matrices, Section 3.2: the Fourier
integral of a uniform letter, the probability of zero sum with balanced signs, the two covariance
matrices and Lemma 3.2. The two alphabets are A = {0, e₁, ..., e_r} and Q = {0, 1}^r. -/

noncomputable section
namespace FiniteMath.Verification.BallsBalance
open Finset Matrix
open scoped Classical

open MeasureTheory
open scoped Real

/-- The letters 0, e₁, ..., e_r. -/
def A (r : ℕ) : Finset (Fin r → ℕ) := insert 0 (univ.image fun i => Pi.single i 1)

/-- The cube {0, 1}^r. -/
def Q (r : ℕ) : Finset (Fin r → ℕ) := Fintype.piFinset fun _ => {0, 1}

/-- The scalar product of a phase vector with a letter. -/
def dotp {r : ℕ} (θ : Fin r → ℝ) (x : Fin r → ℕ) : ℝ := ∑ a, θ a * x a

/-- The characteristic function of a uniform letter from L. -/
def phi {r : ℕ} (L : Finset (Fin r → ℕ)) (θ : Fin r → ℝ) : ℂ :=
  (∑ x ∈ L, Complex.exp (dotp θ x * Complex.I)) / #L

/-- The cube [-π, π]^r. -/
def cube (r : ℕ) : Set (Fin r → ℝ) := Set.Icc (fun _ => -π) (fun _ => π)

/-- I_n(L). -/
def In {r : ℕ} (L : Finset (Fin r → ℕ)) (n : ℕ) : ℝ :=
  ((2 * π) ^ r)⁻¹ * ∫ θ in cube r, ‖phi L θ‖ ^ n

/-- The covariance matrix of a uniform letter from L. -/
def cov {r : ℕ} (L : Finset (Fin r → ℕ)) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun a b => (∑ x ∈ L, (x a : ℝ) * x b) / #L - (∑ x ∈ L, (x a : ℝ)) / #L * ((∑ x ∈ L, (x b : ℝ)) / #L)

/-- The assignments of letters from L to the index set ι whose sum with the signs σ is v. -/
def hits {r : ℕ} {ι : Type} [Fintype ι] (L : Finset (Fin r → ℕ)) (σ : ι → ℤ) (v : Fin r → ℤ) :
    Finset (ι → Fin r → ℕ) :=
  {x ∈ Fintype.piFinset fun _ => L | ∀ a, ∑ i, σ i * (x i a : ℤ) = v a}

/-- The probability of the signed sum v for independent uniform letters from L. -/
def prob {r : ℕ} {ι : Type} [Fintype ι] (L : Finset (Fin r → ℕ)) (σ : ι → ℤ) (v : Fin r → ℤ) : ℝ :=
  #(hits L σ v) / (#L : ℝ) ^ Fintype.card ι

/-- The all-ones matrix. -/
def ones (r : ℕ) : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun _ _ => 1

/-- With as many plus as minus signs the probability of zero sum is I_n(L). -/
theorem zero_sum {r : ℕ} {L : Finset (Fin r → ℕ)} (hL : L = A r ∨ L = Q r) {ι : Type} [Fintype ι]
    (σ : ι → ℤ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (balanced : ∑ i, σ i = 0) :
    prob L σ 0 = In L (Fintype.card ι) := (_root_.BallsBalance.both r hL).1.balanced σ hσ balanced

/-- Lemma 3.2, first part. The constant depends on r only. -/
theorem balance_leading {r : ℕ} {L : Finset (Fin r → ℕ)} (hL : L = A r ∨ L = Q r) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |In L n / ((2 * π * n) ^ (-(r : ℝ) / 2) * (cov L).det ^ (-(1 : ℝ) / 2)) - 1| ≤ C / n := by
  obtain ⟨h, d, B, hB⟩ := _root_.BallsBalance.both r hL
  obtain ⟨C, -, m⟩ := h.first B hB d
  exact ⟨C, m⟩

/-- Lemma 3.2, second part. The remaining letters are indexed by ι, so a = n - #ι. The signs are
arbitrary with sum of absolute value b, and v is any integer vector. -/
theorem balance_signs {r : ℕ} {L : Finset (Fin r → ℕ)} (hL : L = A r ∨ L = Q r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] (n : ℕ), 1 ≤ n → Fintype.card ι ≤ n → n ≤ 2 * Fintype.card ι →
      ∀ σ : ι → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) → ∀ v : Fin r → ℤ,
      |prob L σ v / In L n - 1| ≤
        C * (((n : ℝ) - Fintype.card ι) + ((∑ i, σ i : ℤ) : ℝ) ^ 2 + ∑ a, (v a : ℝ) ^ 2) / n := by
  obtain ⟨C, c0, m⟩ := (_root_.BallsBalance.both r hL).1.balance
  exact ⟨C, c0, m⟩

/-- The two covariance matrices and their determinants. -/
theorem covariances (r : ℕ) :
    cov (A r) = (1 / ((r : ℝ) + 1)) • (1 : Matrix (Fin r) (Fin r) ℝ) - (1 / ((r : ℝ) + 1) ^ 2) • ones r ∧
    cov (Q r) = (1 / 4 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) ∧
    (cov (A r)).det = 1 / ((r : ℝ) + 1) ^ (r + 1) ∧ (cov (Q r)).det = 1 / 4 ^ r := ⟨_root_.BallsBalance.cov_A r, _root_.BallsBalance.cov_Q r, _root_.BallsBalance.det_A r, _root_.BallsBalance.det_Q r⟩

end FiniteMath.Verification.BallsBalance
