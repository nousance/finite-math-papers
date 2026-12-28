module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # Relations between the rows

Paper 8, Lemma 4.1. Here x = m / k and W = ⌊k x^(1/4)⌋. Rational numbers with odd denominators
form the ring O of the paper, and such a number reduces modulo two to the parity
of its numerator. The first range is k ≤ log m. -/

noncomputable section
namespace FiniteMath.Verification.MarginRelations
open Finset
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | X i j = true} = a) ∧ ∀ j, #{i | X i j = true} = c

/-- The deficiency m - rk X, with the rank over the reals. -/
def deficiency {m n : ℕ} (X : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank

/-- The weight bound of short relations. -/
def weight (k m : ℕ) : ℕ := ⌊(k : ℝ) * ((m : ℝ) / k) ^ (1 / 4 : ℝ)⌋₊

/-- The vector X^T v has equal entries. -/
def Constant {m n : ℕ} {R : Type} [AddCommMonoid R] (X : Fin m → Fin n → Bool) (v : Fin m → R) : Prop :=
  ∃ q, ∀ j, ∑ i, (if X i j then v i else 0) = q

/-- Lemma 4.1. The embedding P lists the pivot rows P₁, and ι lists i₁, ..., i_r. The
words w a are reduced from the words σ a in the second range. -/
theorem relations : ∃ m₀ : ℕ, ∀ m n k a c : ℕ, m₀ ≤ m → 0 < n → 1 ≤ k → 0 < c →
    ∀ X : Fin m → Fin n → Bool, Regular a c X → k ≤ deficiency X →
      ∃ (k₁ r : ℕ) (U : Finset (Fin m)) (P : Fin k₁ ↪ Fin m) (i₀ : Fin m) (ι : Fin r ↪ Fin m)
        (w : Fin k₁ → Fin m → ZMod 2) (V : Fin m → Fin r → ℚ),
        k₁ + r = k ∧ (∀ a, P a ∈ U) ∧ i₀ ∉ U ∧ (∀ l, ι l ∉ U ∧ ι l ≠ i₀) ∧
        -- Part 1
        (∀ a b, w a (P b) = if a = b then 1 else 0) ∧ (∀ a, Constant X (w a)) ∧
        ((k : ℝ) ≤ Real.log m → (∀ a, ∀ i ∉ U, w a i = 0) ∧ #U ≤ k₁ * weight k m) ∧
        (Real.log m < k → U = univ.map P ∧ ∃ σ : Fin k₁ → Fin m → ZMod 2,
          (∀ a, #{i | σ a i ≠ 0} ≤ weight k m) ∧ ∀ a, w a ∈ Submodule.span (ZMod 2) (Set.range σ)) ∧
        -- Part 2
        (∀ i l, Odd (V i l).den) ∧
        (∀ l, (∀ a, V (P a) l = 0) ∧ V i₀ l = 0 ∧ ∀ l', V (ι l') l = if l' = l then 1 else 0) ∧
        (∀ l, Constant X fun i => V i l) ∧
        -- Part 3
        ∀ z : Fin r → ZMod 2, z ≠ 0 → ∀ u : ZMod 2,
          (weight k m : ℤ) - k < #{i | i ∉ U ∧ ∑ l, ((V i l).num : ZMod 2) * z l = u} := by
  sorry

end FiniteMath.Verification.MarginRelations
