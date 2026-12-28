module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-! # Reduction modulo a prime does not raise the rank -/

noncomputable section
namespace FiniteMath.SymmFirst
open Matrix
open scoped Classical

theorem exists_rows {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n]
    (B : Matrix m n K) : ∃ f : Fin B.rank → m, LinearIndependent K (B.submatrix f id).row := by
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' K B.row
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hc : Fintype.card κ = B.rank := by
    rw [← finrank_span_range_row, ← hs, finrank_span_eq_card hl]
  let e : Fin B.rank ≃ κ := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨a ∘ e, hl.comp e e.injective⟩

theorem exists_minor {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n]
    (B : Matrix m n K) : ∃ (f : Fin B.rank → m) (g : Fin B.rank → n), (B.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_rows B
  set A := B.submatrix f id with hA
  have r : Aᵀ.rank = B.rank := by
    rw [rank_transpose, hf.rank_matrix, Fintype.card_fin]
  obtain ⟨g, hg⟩ := exists_rows Aᵀ
  refine ⟨f, g ∘ Fin.cast r.symm, ?_⟩
  have h1 : LinearIndependent K (B.submatrix f (g ∘ Fin.cast r.symm))ᵀ.row :=
    hg.comp (Fin.cast r.symm) (Fin.cast_injective _)
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← isUnit_transpose]
  exact linearIndependent_rows_iff_isUnit.1 h1

theorem rank_reduce {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n]
    (B : Matrix m n ℤ) : (B.map (Int.cast : ℤ → K)).rank ≤ (B.map (Int.cast : ℤ → ℚ)).rank := by
  obtain ⟨f, g, h⟩ := exists_minor (B.map (Int.cast : ℤ → K))
  have e : ∀ {F : Type} [Field F], ((B.map (Int.cast : ℤ → F)).submatrix f g).det =
      (((B.submatrix f g).det : ℤ) : F) := by
    intro F _
    exact ((Int.castRingHom F).map_det (B.submatrix f g)).symm
  rw [e] at h
  have h2 : ((B.map (Int.cast : ℤ → ℚ)).submatrix f g).det ≠ 0 := by
    rw [e]; intro h0; exact h (by rw [Int.cast_eq_zero.1 h0, Int.cast_zero])
  have h3 := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h2))
  rw [Fintype.card_fin] at h3
  exact h3.symm.le.trans (rank_submatrix_le _ _ _)

end FiniteMath.SymmFirst
