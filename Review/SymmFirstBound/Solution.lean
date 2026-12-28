module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmFirstProof.First

@[expose] public section

/-! # The two-sets inequality and the first upper bound

Paper 11, Propositions C.3 and E.4. The bounded-torsion Freiman-Ruzsa theorem is a
hypothesis: at the prime `q` for the first statement, at every prime for the second. -/

noncomputable section
namespace FiniteMath.Verification.SymmFirstBound
open Finset
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- A binary word read modulo `q`. -/
def word (q : ℕ) {m : ℕ} (x : Fin m → Bool) : Fin m → ZMod q := fun i => if x i then 1 else 0

/-- The rational 0/1 matrix of a table. -/
def rational {n : ℕ} (X : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

/-- Proposition C.3. -/
theorem two_sets (q : ℕ) [Fact q.Prime] (C : ℕ) (hFR : FreimanRuzsa q C) (η γ : ℝ)
    (h0 : 0 < γ) (h1 : γ < 1) (hη : 2/(q:ℝ) < η) (hη1 : η ≤ 1) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (m : ℕ) (W : Matrix (Fin m) (Fin m) (ZMod q)), IsUnit W.det →
      ∀ X Y : Finset (Fin m → Bool), X.Nonempty → Y.Nonempty →
        η * (X.card * Y.card) < (((X ×ˢ Y).filter fun t =>
          word q t.2 ⬝ᵥ W.mulVec (word q t.1) = 0 ∨
            word q t.2 ⬝ᵥ W.mulVec (word q t.1) = 1).card : ℝ) →
        (X.card : ℝ) * Y.card ≤ C₀ * (2:ℝ)^((1+γ)*m) := by
  exact FiniteMath.SymmFirst.two_sets C hFR η γ h0 h1 hη hη1

/-- Proposition E.4, for the number `N(n, ≤ t)` of symmetric 0/1 matrices of order `n` with
free diagonal and rational rank at most `t`. -/
theorem first_upper_bound (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n t : ℕ, n₀ ≤ n → t ≤ n →
      Real.logb 2 (((univ : Finset (Fin n → Fin n → Bool)).filter fun X =>
        (∀ i j, X i j = X j i) ∧ (rational X).rank ≤ t).card : ℝ) ≤ t*n/2 + ε*(n:ℝ)^2 := by
  exact FiniteMath.SymmFirst.first_bound hFR ε hε

end FiniteMath.Verification.SymmFirstBound
