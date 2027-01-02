module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Review.BallsSignsProof.Bridge

@[expose] public section

/-! # One choice of signs for the whole ball

Companion to Paper 8, The largest rank balls in regular binary matrices, Theorem 2.1 with displays (2)
and (3). The center X is any binary square of order n, with no condition on its line sums. The bound of
Kupavskii and Weltge that the paper cites is proved in Paper 5 and is not assumed here. -/

noncomputable section
namespace FiniteMath.Verification.BallsSigns
open Finset Matrix
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- Y - X as a real matrix. -/
def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- S = 1 - 2X. -/
def signs {n : ℕ} (X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 - 2 * if X i j then (1 : ℝ) else 0

/-- A list of signs. -/
def Signs {n : ℕ} (σ : Fin n → ℝ) : Prop := ∀ i, σ i = 1 ∨ σ i = -1

/-- The errors: the cells where S differs from the product of the two sign lists. -/
def errors {n : ℕ} (X : Table n) (σ τ : Fin n → ℝ) : Finset (Fin n × Fin n) :=
  {p | signs X p.1 p.2 ≠ σ p.1 * τ p.2}

/-- Two sign lists with the least number of errors. -/
def Minimizing {n : ℕ} (X : Table n) (σ τ : Fin n → ℝ) : Prop :=
  Signs σ ∧ Signs τ ∧ ∀ σ' τ', Signs σ' → Signs τ' → #(errors X σ τ) ≤ #(errors X σ' τ')

/-- Display (2): D is the product of the signs with a binary matrix that is zero at every error. -/
def Fixed {n : ℕ} (X : Table n) (σ τ : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ Z : Matrix (Fin n) (Fin n) ℝ, (∀ i j, D i j = σ i * τ j * Z i j) ∧
    (∀ i j, Z i j = 0 ∨ Z i j = 1) ∧ ∀ p ∈ errors X σ τ, Z p.1 p.2 = 0

/-- The possible differences are the matrices with entries zero or S. -/
theorem possible {n : ℕ} (X : Table n) (D : Matrix (Fin n) (Fin n) ℝ) :
    (∃ Y, D = difference Y X) ↔ ∀ i j, D i j = 0 ∨ D i j = signs X i j := _root_.BallsSigns.possible X D

/-- Theorem 2.1. Apart from C K_t^n e^(-cn) tables Y, every difference of real rank t has the form (2)
for the given minimizing signs. The constants depend on t only. -/
theorem one_pattern {t : ℕ} (ht : 1 ≤ t) : ∃ C c : ℝ, 0 < c ∧ ∀ (n : ℕ) (X : Table n) (σ τ : Fin n → ℝ),
    Minimizing X σ τ →
    (#{Y : Table n | (difference Y X).rank = t ∧ ¬ Fixed X σ τ (difference Y X)} : ℝ) ≤
      C * (((t : ℝ) + 1) * 2 ^ t) ^ n * Real.exp (-(c * n)) := _root_.BallsSigns.table_count ht

/-- The converse in Theorem 2.1. Every binary Z of rank t that is zero at the errors gives a possible
difference of rank t. This holds for any two sign lists. -/
theorem converse {n t : ℕ} (X : Table n) {σ τ : Fin n → ℝ} (hσ : Signs σ) (hτ : Signs τ)
    (Z : Matrix (Fin n) (Fin n) ℝ) (bin : ∀ i j, Z i j = 0 ∨ Z i j = 1)
    (zero : ∀ p ∈ errors X σ τ, Z p.1 p.2 = 0) (rank : Z.rank = t) :
    ∃ Y, (∀ i j, difference Y X i j = σ i * τ j * Z i j) ∧ (difference Y X).rank = t := _root_.BallsSigns.converse X hσ hτ Z bin zero rank

/-- Display (3). The labels in A and B lie in signed copies of the bit cube, and x P⁻¹ y is zero or the
sign c for all pairs. The product of the two sizes is at most K_t = (t + 1) 2^t, with strict
inequality unless both lists span. -/
theorem product {t : ℕ} (P : Matrix (Fin t) (Fin t) ℝ) (inv : IsUnit P.det) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (A B : Finset (Fin t → ℝ)) (s s' : Fin t → ℝ)
    (ca : ∀ x ∈ A, ∀ a, x a = 0 ∨ x a = s a) (cb : ∀ y ∈ B, ∀ a, y a = 0 ∨ y a = s' a)
    (pair : ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ P⁻¹ *ᵥ y = 0 ∨ x ⬝ᵥ P⁻¹ *ᵥ y = c) :
    #A * #B ≤ (t + 1) * 2 ^ t ∧ (#A * #B = (t + 1) * 2 ^ t →
      Submodule.span ℝ (A : Set (Fin t → ℝ)) = ⊤ ∧ Submodule.span ℝ (B : Set (Fin t → ℝ)) = ⊤) := _root_.BallsSigns.signed_product P inv hc A B s s' ca cb pair

end FiniteMath.Verification.BallsSigns
