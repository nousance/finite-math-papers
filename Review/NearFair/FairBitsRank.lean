module

public import Review.NearFair.Relations
public import Review.UniformCorank.Statement
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

@[expose] public section

namespace NearFair

open Matrix Submodule
noncomputable section

theorem matrix_rank_le_of_independent_subfamilies
    {K L : Type*} [Field K] [Field L] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin m) (Fin n) L)
    (h : ∀ r : ℕ, ∀ f : Fin r → Fin m,
      LinearIndependent K (fun i => A (f i)) →
        LinearIndependent L (fun i => B (f i))) : A.rank ≤ B.rank := by
  classical
  obtain ⟨v, hv, _, hli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  choose f hf using hv
  have hA : LinearIndependent K (fun i => A (f i)) := by
    convert hli using 1
    funext i
    exact hf i
  have hB := h _ f hA
  have hBB : LinearIndependent L (B.submatrix f id).row := by
    convert hB using 1
    funext i j
    rfl
  have hsub : (B.submatrix f id).rank = Module.finrank K (Submodule.span K (Set.range A.row)) := by
    simpa only [Fintype.card_fin] using
      (LinearIndependent.rank_matrix (M := B.submatrix f id) hBB)
  rw [← A.finrank_span_range_row, ← hsub]
  exact B.rank_submatrix_le f id

theorem matrix_rank_algebraMap {K L : Type*} [Field K] [Field L]
    [Algebra K L] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    (A.map (algebraMap K L)).rank = A.rank := by
  apply Nat.le_antisymm
  · apply matrix_rank_le_of_independent_subfamilies
    intro r f hf
    exact linearIndependent_algebraMap_comp_iff.mp hf
  · apply matrix_rank_le_of_independent_subfamilies
    intro r f hf
    exact linearIndependent_algebraMap_comp_iff.mpr hf

/-- The real zero-one matrix corresponding to a Boolean matrix. -/
def realBitMatrix {m n : ℕ} (W : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => Tikhomirov.bit (W i j)

theorem realBitMatrix_eq_map {m n : ℕ} (W : Fin m → Fin n → Bool) :
    realBitMatrix W = (UniformCorank.bitMatrix W).map (algebraMap ℚ ℝ) := by
  ext i j
  cases h : W i j <;>
    simp [realBitMatrix, Tikhomirov.bit, UniformCorank.bitMatrix, UniformCorank.bitOf, h]

theorem signMatrixRect_eq_map {m n : ℕ} (W : Fin m → Fin n → Bool) :
    signMatrixRect W = (UniformCorank.signMatrix W).map (algebraMap ℚ ℝ) := by
  ext i j
  cases h : W i j <;>
    simp [signMatrixRect, UniformCorank.signMatrix, UniformCorank.signOf, h]

theorem realBitMatrix_rank_rat {m n : ℕ} (W : Fin m → Fin n → Bool) :
    (realBitMatrix W).rank = (UniformCorank.bitMatrix W).rank := by
  rw [realBitMatrix_eq_map]
  exact matrix_rank_algebraMap _

theorem signMatrixRect_rank_rat {m n : ℕ} (W : Fin m → Fin n → Bool) :
    (signMatrixRect W).rank = (UniformCorank.signMatrix W).rank := by
  rw [signMatrixRect_eq_map]
  exact matrix_rank_algebraMap _

end
end NearFair
