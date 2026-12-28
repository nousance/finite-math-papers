module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.BasicMatrix

@[expose] public section

/-! # Basic zero-one matrices

The entries are zero or one and rank is taken over the reals.
A basic matrix has distinct nonzero rows and distinct nonzero columns. -/

noncomputable section
namespace FiniteMath.Verification.ProductBasic

theorem basic_matrix {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (binary : ∀ i j, M i j = 0 ∨ M i j = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (nzRow : ∀ i, M.row i ≠ 0) (nzCol : ∀ j, M.col j ≠ 0)
    (d k : ℕ) (hk : k ≤ d) (rank : M.rank ≤ d)
    (a : 2^k*(d-k+2) < 2*(Fintype.card I+1))
    (b : 2^k*(d-k+2) < 2*(Fintype.card J+1)) :
    (Fintype.card I+1)*(Fintype.card J+1) ≤ (2^(d-k)+k)*2^k*(d-k+1) := by
  exact SignProjection.Model.basic_matrix M binary rows cols nzRow nzCol d k hk rank a b

#print axioms basic_matrix

variable {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (binary : ∀ i j, M i j = 0 ∨ M i j = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (nzRow : ∀ i, M.row i ≠ 0) (nzCol : ∀ j, M.col j ≠ 0)

include binary rows cols nzRow nzCol in
/-- Level two at rank six gives 360, strictly below 19 squared. -/
theorem six (rank : M.rank ≤ 6) : min (Fintype.card I) (Fintype.card J) ≤ 17 := by
  by_contra! above
  have upper := basic_matrix M binary rows cols nzRow nzCol 6 2 (by decide) rank
    (by omega) (by omega)
  have lower := Nat.mul_le_mul (show 19 ≤ Fintype.card I+1 by omega)
    (show 19 ≤ Fintype.card J+1 by omega)
  exact (show ¬19*19 ≤ (2^(6-2)+2)*2^2*(6-2+1) by decide) (lower.trans upper)

#print axioms six

include binary rows cols nzRow nzCol in
/-- Level three at rank seven gives 760, strictly below 28 squared. -/
theorem seven (rank : M.rank ≤ 7) : min (Fintype.card I) (Fintype.card J) ≤ 26 := by
  by_contra! above
  have upper := basic_matrix M binary rows cols nzRow nzCol 7 3 (by decide) rank
    (by omega) (by omega)
  have lower := Nat.mul_le_mul (show 28 ≤ Fintype.card I+1 by omega)
    (show 28 ≤ Fintype.card J+1 by omega)
  exact (show ¬28*28 ≤ (2^(7-3)+3)*2^3*(7-3+1) by decide) (lower.trans upper)

#print axioms seven

end FiniteMath.Verification.ProductBasic
