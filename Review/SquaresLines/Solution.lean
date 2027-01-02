module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.GCD
public import Review.SquaresLinesProof.Lines

@[expose] public section

/-! # How many null lines can occur?

Companion to Paper 8, What makes a dense random regular digraph singular?, the proposition on the
completions of three rows. X is a binary table of order n with all line sums d and Z = X - d/n is
the centered table. For the tables considered X has deficiency one and every minor of order n - 2
of Z is nonzero. Then X has an integer relation a between its rows and an integer relation b
between its columns, each modulo constants, with the greatest common divisor of the differences
equal to one. -/

noncomputable section
namespace FiniteMath.Verification.SquaresLines
open Finset
open scoped Classical

variable {n : ℕ}

/-- All line sums are d. -/
def Regular (X : Fin n → Fin n → Bool) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

def real (X : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if X i j then 1 else 0

/-- Deficiency one and no vanishing minor of order n - 2 of the centered table. The injections
choose the rows and the columns of the minor. -/
def Good (d : ℕ) (X : Fin n → Fin n → Bool) : Prop :=
  n - (real X).rank = 1 ∧
    ∀ f g : Fin (n - 2) → Fin n, Function.Injective f → Function.Injective g →
      ((Matrix.of fun i j => real X i j - (d : ℝ) / n).submatrix f g).det ≠ 0

def bi (b : Bool) : ℤ := if b then 1 else 0

/-- The integer vector a has a constant image under the transpose of X, and only the divisors of
one divide all its differences. -/
def Rel (X : Fin n → Fin n → Bool) (a : Fin n → ℤ) : Prop :=
  (∃ c : ℤ, ∀ k, ∑ l, a l * bi (X l k) = c) ∧ ∀ m : ℤ, (∀ l l', m ∣ a l - a l') → m ∣ 1

/-- F is a set of completions of the same rows outside i, j, k. In each the pair i, j attains the
diameter of a, which is at least the diameter of b, and the greatest common divisor of
a_i - a_j and a_i - a_k is at most G. The null lines are counted as subspaces. -/
theorem lines {d : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (G : ℕ)
    (F : Finset (Fin n → Fin n → Bool))
    (hreg : ∀ X ∈ F, Regular X d) (hgood : ∀ X ∈ F, Good d X)
    (hfix : ∀ X ∈ F, ∀ Y ∈ F, ∀ l, l ≠ i → l ≠ j → l ≠ k → X l = Y l)
    (hmark : ∀ X ∈ F, ∃ a b : Fin n → ℤ, Rel X a ∧ Rel (fun l m => X m l) b ∧
      (∀ l m, |a l - a m| ≤ |a i - a j|) ∧ (∀ l m, |b l - b m| ≤ |a i - a j|) ∧
      Int.gcd (a i - a j) (a i - a k) ≤ G) :
    #(F.image fun X => LinearMap.ker (real X).mulVecLin) ≤ 4 * (G * n ^ 2) + 2 := SquaresLn.lines i j k hij hik hjk G F hreg hgood hfix hmark

end FiniteMath.Verification.SquaresLines
