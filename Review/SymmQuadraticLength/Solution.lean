module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Review.SymmQuadraticLengthProof.Main

@[expose] public section

/-! # Dependence of the rank bound on the length of the relation

Companion to Paper 11 on prescribed off-diagonal entries, Proposition 3.2. -/

noncomputable section
namespace FiniteMath.Verification.SymmQuadraticLength
open Matrix Finset
open scoped Classical

/-- Zero diagonal, entries above the diagonal in `L`, and the symmetric rule (`skew = false`) or the
alternating rule for the entries below. -/
def Allowed {K : Type} [Field K] (L : Finset K) (skew : Bool) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, i < j → A i j ∈ L) ∧
    ∀ i j, A j i = if skew then -A i j else A i j

/-- Proposition 3.2. One absolute constant `C₀` serves every field `K`, every finite `L` without
zero, every primitive relation `z` on `L`, every choice of the letter `a ∈ L`, every order `n` and
both rules. Here `w = ∑_{l ≠ a} |z_l|`, as in display (3). -/
theorem uniform : ∃ C₀ : ℝ, ∀ (K : Type) [Field K] (L : Finset K) (_ : (0:K) ∉ L) (z : K → ℤ)
    (_ : (∑ l ∈ L, z l) = 1) (_ : (∑ l ∈ L, z l • l) = 0) (a : K) (_ : a ∈ L) (n : ℕ) (skew : Bool),
    ∃ A : Matrix (Fin n) (Fin n) K, Allowed L skew A ∧
      (A.rank : ℝ) ≤ C₀ * ((∑ l ∈ L.erase a, (z l).natAbs : ℕ) : ℝ)^2 * Real.sqrt n :=
  SymmQuadraticLength.uniform_real

end FiniteMath.Verification.SymmQuadraticLength
