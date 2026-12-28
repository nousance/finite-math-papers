module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Review.SymmCountRectangleProof.Rational

@[expose] public section

/-! # An exact rational rectangle at polynomial density

Paper 11, Theorem 6.3 for some `β > 0` at any fixed prime `p`, assuming bounded-torsion
Freiman-Ruzsa at `p`. The paper gives `β = 1/5000` at `p = 2`. -/

noncomputable section
namespace FiniteMath.Verification.SymmCountRectangle
open Finset Module
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- The height of a reduced fraction. -/
def height (q : ℚ) : ℝ := max |(q.num : ℝ)| q.den

/-- One exponent `β` serves for every `A`. Let `C` have rank at most `A s` and all minors of height
at most `(s+2)^(A s)`, and let `E` be a set of zeros of `C` of density at least `δ ≥ s^(-β)`.
Then `C` vanishes on a product `X' × Y'` in which `E` has density at least `δ/2`, and each side
loses only `O_A(s^(1-β))` bits. -/
theorem rectangle (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) :
    ∃ β : ℝ, 0 < β ∧ ∀ A : ℝ, 1 ≤ A → ∃ (B : ℝ) (s₀ : ℕ), ∀ s : ℕ, s₀ ≤ s →
      ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (C : Matrix X Y ℚ),
      (C.rank : ℝ) ≤ A*s →
      (∀ (n : ℕ) (I : Fin n → X) (J : Fin n → Y), Function.Injective I → Function.Injective J →
        height (C.submatrix I J).det ≤ ((s:ℝ)+2)^(A*s)) →
      ∀ (E : Finset (X × Y)), (∀ q ∈ E, C q.1 q.2 = 0) →
      ∀ δ : ℝ, (s:ℝ)^(-β) ≤ δ → δ * (Fintype.card X * Fintype.card Y) ≤ E.card →
      ∃ (X' : Finset X) (Y' : Finset Y), X'.Nonempty ∧ Y'.Nonempty ∧
        (∀ x ∈ X', ∀ y ∈ Y', C x y = 0) ∧
        δ/2 * (X'.card * Y'.card) ≤ ((E.filter fun q => q.1 ∈ X' ∧ q.2 ∈ Y').card : ℝ) ∧
        Real.logb 2 (Fintype.card X / X'.card) ≤ B * (s:ℝ)^(1-β) ∧
        Real.logb 2 (Fintype.card Y / Y'.card) ≤ B * (s:ℝ)^(1-β) := by
  exact FiniteMath.SymmCount.rectangle p Cf hFR

end FiniteMath.Verification.SymmCountRectangle
