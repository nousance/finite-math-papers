module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Rank of a block matrix with an invertible corner -/

namespace FiniteMath.SymmBias
open Matrix Module

variable {K : Type*} [Field K] {l m n o : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype o]
  [DecidableEq l] [DecidableEq m] [DecidableEq n] [DecidableEq o]

omit [Fintype l] [Fintype o] [DecidableEq l] [DecidableEq m] [DecidableEq n] [DecidableEq o] in
theorem range_diagonal_blocks (A : Matrix l m K) (D : Matrix o n K) :
    LinearMap.range (fromBlocks A 0 0 D).mulVecLin =
      ((LinearMap.range A.mulVecLin).prod (LinearMap.range D.mulVecLin)).map
        (LinearEquiv.sumArrowLequivProdArrow l o K K).symm.toLinearMap := by
  ext v
  simp only [LinearMap.mem_range, Submodule.mem_map, Submodule.mem_prod, mulVecLin_apply]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(A *ᵥ (x ∘ Sum.inl), D *ᵥ (x ∘ Sum.inr)), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
    rw [fromBlocks_mulVec]
    ext i; rcases i with i | i <;> simp
  · rintro ⟨⟨a, b⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
    refine ⟨Sum.elim x y, ?_⟩
    rw [fromBlocks_mulVec]
    simp only at hx hy
    ext i; rcases i with i | i <;> simp [hx, hy]

omit [DecidableEq l] [DecidableEq m] [DecidableEq n] [DecidableEq o] in
theorem rank_diagonal_blocks (A : Matrix l m K) (D : Matrix o n K) :
    (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  rw [← finrank_range_mulVecLin, range_diagonal_blocks, LinearEquiv.finrank_map_eq, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin]
  rw [LinearEquiv.finrank_eq (Submodule.prodEquiv _ _), Module.finrank_prod]

/-- Rank through a Schur complement. -/
theorem rank_schur (A : Matrix m m K) (B : Matrix m n K) (C : Matrix o m K) (D : Matrix o n K)
    (hA : IsUnit A) :
    (fromBlocks A B C D).rank = Fintype.card m + (D - C * A⁻¹ * B).rank := by
  have := hA.invertible
  have key := fromBlocks_eq_of_invertible₁₁ A B C D
  rw [key, rank_mul_eq_left_of_isUnit_det, rank_mul_eq_right_of_isUnit_det, rank_diagonal_blocks,
    rank_of_isUnit A hA, invOf_eq_nonsing_inv]
  · simp
  · simp

end FiniteMath.SymmBias
