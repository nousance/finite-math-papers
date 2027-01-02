module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Review.SquaresVectorsProof.Vectors

@[expose] public section

/-! # The two integer vectors of a table

Companion to Paper 8, What makes a dense random regular digraph singular?, the paragraph before the
bound on slopes. X is a binary table of order n with all line sums d and Z = X - d/n is the centered
table. The tables considered have deficiency one and no vanishing minor of order n - 2 of Z. -/

noncomputable section
namespace FiniteMath.Verification.SquaresVectors
open Finset
open scoped Classical

variable {n : ℕ}

/-- All line sums are d. -/
def Regular (X : Fin n → Fin n → Bool) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def real (X : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if X i j then 1 else 0

/-- The centered table. -/
def centered (d : ℕ) (X : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => real X i j - (d : ℝ) / n

/-- Deficiency one and no vanishing minor of order n - 2 of the centered table. The injections
choose the rows and the columns of the minor. -/
def Good (d : ℕ) (X : Fin n → Fin n → Bool) : Prop :=
  n - (real X).rank = 1 ∧
    ∀ f g : Fin (n - 2) → Fin n, Function.Injective f → Function.Injective g →
      ((centered d X).submatrix f g).det ≠ 0

def bi (b : Bool) : ℤ := if b then 1 else 0

/-- The integer vector a has a constant image under the transpose of X, and only the divisors of
one divide all its differences. -/
def Rel (X : Fin n → Fin n → Bool) (a : Fin n → ℤ) : Prop :=
  (∃ c : ℤ, ∀ k, ∑ l, a l * bi (X l k) = c) ∧ ∀ m : ℤ, (∀ l l', m ∣ a l - a l') → m ∣ 1

def transposed (X : Fin n → Fin n → Bool) : Fin n → Fin n → Bool := fun l m => X m l

/-- The centered table has rank n - 2. -/
theorem centered_rank (hn : 2 ≤ n) {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d)
    (hG : Good d X) : (centered d X).rank = n - 2 := by
  obtain ⟨a, h, -⟩ := SquaresLn.vectors hn hX hG
  exact SquaresLn.centered_rank hn hX hG h

/-- The vector a: with the constants it spans the kernel of the transpose of the centered table, its
entries are distinct, its differences are at most exp(2 n log n), and they are unique up to a common
sign. -/
theorem left_vector (hn : 2 ≤ n) {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d)
    (hG : Good d X) :
    ∃ a : Fin n → ℤ, Rel X a ∧
      (∀ z : Fin n → ℝ, Matrix.vecMul z (centered d X) = 0 ↔ ∃ x y : ℝ, ∀ l, z l = x + y * a l) ∧
      Function.Injective a ∧ (∀ l m, |((a l - a m : ℤ) : ℝ)| ≤ Real.exp (2 * n * Real.log n)) ∧
      ∀ a', Rel X a' → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ l m, a' l - a' m = e * (a l - a m) := by
  obtain ⟨a, h, h1, h2, h3, h4⟩ := SquaresLn.vectors hn hX hG
  refine ⟨a, h, fun z => Iff.trans ?_ (h1 z), h2, h3, h4⟩
  exact funext_iff

/-- The vector b, defined the same way on the right. -/
theorem right_vector (hn : 2 ≤ n) {X : Fin n → Fin n → Bool} {d : ℕ} (hX : Regular X d)
    (hG : Good d X) :
    ∃ b : Fin n → ℤ, Rel (transposed X) b ∧
      (∀ z : Fin n → ℝ, Matrix.mulVec (centered d X) z = 0 ↔ ∃ x y : ℝ, ∀ l, z l = x + y * b l) ∧
      Function.Injective b ∧ (∀ l m, |((b l - b m : ℤ) : ℝ)| ≤ Real.exp (2 * n * Real.log n)) ∧
      ∀ b', Rel (transposed X) b' → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ l m, b' l - b' m = e * (b l - b m) := by
  obtain ⟨a, h, h1, h2, h3, h4⟩ := SquaresLn.vectors hn (SquaresLn.regular_tr hX) (SquaresLn.good_tr hG)
  refine ⟨a, h, fun z => Iff.trans ?_ (h1 z), h2, h3, h4⟩
  refine funext_iff.trans (forall_congr' fun k => ?_)
  have : (centered d X).mulVec z k = ∑ l, z l * (SquaresLn.real (SquaresLn.tr X) l k - (d : ℝ) / n) :=
    (sum_congr rfl fun l _ => mul_comm _ _ : ∑ l, centered d X k l * z l = _)
  rw [this]; rfl

end FiniteMath.Verification.SquaresVectors
