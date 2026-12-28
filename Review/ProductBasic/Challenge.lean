module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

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
  sorry

variable {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (binary : ∀ i j, M i j = 0 ∨ M i j = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (nzRow : ∀ i, M.row i ≠ 0) (nzCol : ∀ j, M.col j ≠ 0)

include binary rows cols nzRow nzCol in
/-- Level two at rank six gives 360, strictly below 19 squared. -/
theorem six (rank : M.rank ≤ 6) : min (Fintype.card I) (Fintype.card J) ≤ 17 := by
  sorry

include binary rows cols nzRow nzCol in
/-- Level three at rank seven gives 760, strictly below 28 squared. -/
theorem seven (rank : M.rank ≤ 7) : min (Fintype.card I) (Fintype.card J) ≤ 26 := by
  sorry

end FiniteMath.Verification.ProductBasic
