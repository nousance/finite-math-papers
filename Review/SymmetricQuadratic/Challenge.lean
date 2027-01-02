module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! # Quadratic growth under a primitive relation

Bukh's conjecture following Theorem 3 of arXiv:1508.00145v5. The first
conclusion covers all orders, with the field and the finite set fixed.
In the symmetric case the restriction then holds on both sides of the
diagonal. In the alternating case it concerns the strict upper triangle. -/

noncomputable section
namespace FiniteMath.Verification.SymmetricQuadratic
open Matrix Finset
open scoped Classical
variable {K : Type} [Field K]

/-- Integer coefficients, with their sum equal to one over the integers. -/
def Primitive (L : Finset K) : Prop :=
  ∃ z : K → ℤ, (∑ l ∈ L, z l) = 1 ∧ (∑ l ∈ L, z l • l) = 0

def Allowed (L : Finset K) (skew : Bool) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, i < j → A i j ∈ L) ∧
    ∀ i j, A j i = if skew then -A i j else A i j

/-- For every order, the square of the rank is at most a constant times
the order, for either sign of the transpose rule. -/
theorem rank_bound (L : Finset K) (hL : Primitive L) :
    ∃ C : ℕ, ∀ (n : ℕ) (skew : Bool), ∃ A : Matrix (Fin n) (Fin n) K,
      Allowed L skew A ∧ A.rank ^ 2 ≤ C * n := by
  sorry

/-- For every sufficiently large rank budget r, an L-matrix of order at
least r²/C exists. In addition the matrix can be taken symmetric. -/
theorem quadratic (L : Finset K) (hL : Primitive L) :
    ∃ C r₀ : ℕ, 0 < C ∧ ∀ r : ℕ, r₀ ≤ r →
      ∃ n : ℕ, r ^ 2 ≤ C * n ∧ ∃ A : Matrix (Fin n) (Fin n) K,
        (∀ i, A i i = 0) ∧ (∀ i j, i ≠ j → A i j ∈ L) ∧
          A.IsSymm ∧ A.rank ≤ r := by
  sorry

end FiniteMath.Verification.SymmetricQuadratic
