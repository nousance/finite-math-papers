module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.BinaryProductProof.SharpBasic
public import Review.BinaryProductProof.SharpExamples

@[expose] public section

/-! # Sharp smaller dimensions at real ranks six and seven

ProductBasic.six supplies the upper bound 17. These statements give the
improved upper bound 25 at rank seven and attainment of both bounds.
A basic binary matrix has nonzero pairwise distinct rows, and likewise
for columns. There is no assumption of maximality or of a factorization.
-/

noncomputable section
namespace FiniteMath.Verification.ProductBasicSharp

theorem seven {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ)
    (binary : ∀ i j, M i j = 0 ∨ M i j = 1)
    (rows : Function.Injective M.row) (cols : Function.Injective M.col)
    (nzRow : ∀ i, M.row i ≠ 0) (nzCol : ∀ j, M.col j ≠ 0)
    (rank : M.rank ≤ 7) : min (Fintype.card I) (Fintype.card J) ≤ 25 := by
  exact SignProjection.Small.seven M binary rows cols nzRow nzCol rank

#print axioms seven

theorem attains_six :
    ∃ M : Matrix (Fin 17) (Fin 19) ℝ, M.rank = 6 ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      Function.Injective M.row ∧ Function.Injective M.col ∧
      (∀ i, M.row i ≠ 0) ∧ (∀ j, M.col j ≠ 0) := by
  exact SignProjection.Small.exampleSix

#print axioms attains_six

theorem attains_seven :
    ∃ M : Matrix (Fin 25) (Fin 27) ℝ, M.rank = 7 ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      Function.Injective M.row ∧ Function.Injective M.col ∧
      (∀ i, M.row i ≠ 0) ∧ (∀ j, M.col j ≠ 0) := by
  exact SignProjection.Small.exampleSeven

#print axioms attains_seven

end FiniteMath.Verification.ProductBasicSharp
