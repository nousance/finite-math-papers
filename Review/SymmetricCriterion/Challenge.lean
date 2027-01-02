module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs

@[expose] public section

/-! # A linear obstruction for hollow symmetric and alternating matrices

In any field the absence of a primitive integer relation forces a bound on
the order in terms of the rank. Only the upper triangle must lie in L for
the alternating case. The primitivity and entry conditions are the same as
in the separate square-root construction. -/

noncomputable section
namespace FiniteMath.Verification.SymmetricCriterion
open Matrix Finset
open scoped Classical
variable {K : Type} [Field K]

/-- Integer coefficients, with their sum equal to one over the integers. -/
def Primitive (L : Finset K) : Prop :=
  ∃ z : K → ℤ, (∑ l ∈ L, z l) = 1 ∧ (∑ l ∈ L, z l • l) = 0

def Allowed (L : Finset K) (skew : Bool) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, i < j → A i j ∈ L) ∧
    ∀ i j, A j i = if skew then -A i j else A i j

/-- The obstruction holds uniformly over both choices of sign and over all fields. -/
theorem linear_bound (L : Finset K) (hn : ¬Primitive L) {n : ℕ} {skew : Bool}
    (A : Matrix (Fin n) (Fin n) K) (h : Allowed L skew A) :
    n ≤ L.card * A.rank + 1 := by
  sorry

/-- Along any sequence of orders with a common square-root rank bound,
the orders stay bounded unless the alphabet admits a primitive relation. -/
theorem primitive_of_growth (L : Finset K) (skew : Bool)
    (hg : ∃ C : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ A : Matrix (Fin n) (Fin n) K,
      Allowed L skew A ∧ A.rank ^ 2 ≤ C * n) :
    Primitive L := by
  sorry

/-- Exact criterion for square-root rank at every order, for each prescribed
sign of the transpose rule. -/
theorem all_orders_iff (L : Finset K) (skew : Bool) :
    Primitive L ↔ ∃ C : ℕ, ∀ n : ℕ, ∃ A : Matrix (Fin n) (Fin n) K,
      Allowed L skew A ∧ A.rank ^ 2 ≤ C * n := by
  sorry

end FiniteMath.Verification.SymmetricCriterion
