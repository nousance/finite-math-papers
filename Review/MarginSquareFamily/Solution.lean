module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Real.Basic
public import Review.MarginSquareProof.Answer

@[expose] public section

/-! # Squares outside the minor condition

Paper 8, the proposition of Section 14 on squares outside the minor condition. There are regular
squares of density 3/7 and arbitrarily large order with deficiency one such that every minor of
order n - 2 of the centered matrix X - p J is nonzero. -/

noncomputable section
namespace FiniteMath.Verification.MarginSquareFamily
open Finset
open scoped Classical

/-- A binary square with p n ones in every row and in every column. -/
def Regular {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  (∀ i, (#{j | X i j = true} : ℝ) = p * n) ∧ ∀ j, (#{i | X i j = true} : ℝ) = p * n

/-- The rank deficiency D = n - rk X over the reals. -/
def deficiency {n : ℕ} (X : Fin n → Fin n → Bool) : ℕ :=
  n - (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank

/-- The centered matrix Z = X - p J. -/
def centered {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if X i j then (1 : ℝ) else 0) - p

/-- For every s ≥ 0 there is a regular square of density 3/7 and order 14(7s + 1) with D = 1 in
which every minor of order n - 2 of Z is nonzero. The injections f and g choose the rows and
the columns of the minor. -/
theorem square_family (s : ℕ) :
    ∃ X : Fin (14 * (7 * s + 1)) → Fin (14 * (7 * s + 1)) → Bool,
      Regular (3 / 7) X ∧ deficiency X = 1 ∧
        ∀ f g : Fin (14 * (7 * s + 1) - 2) → Fin (14 * (7 * s + 1)),
          Function.Injective f → Function.Injective g →
            ((centered (3 / 7) X).submatrix f g).det ≠ 0 := by
  exact _root_.MarginSquare.square_family s

end FiniteMath.Verification.MarginSquareFamily

#print axioms FiniteMath.Verification.MarginSquareFamily.square_family
