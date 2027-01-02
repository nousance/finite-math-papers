module

public import FiniteMath.ExactWalk.VolumeBase

@[expose] public section

/-!
# Bases of rational columns over the reals
-/

noncomputable section
namespace LazyWalk.Range

open Finset Matrix
open scoped Classical

/-- Independent rational columns stay a basis of the real column space. -/
lemma basis_real {J : Type} {r : ℕ} (D : Matrix (Fin r) J ℚ) (u : Fin r ↪ J)
    (h : LinearIndependent ℚ (D.col ∘ u)) : Exact.goodBasis (D.map (Rat.castHom ℝ)) u := by
  have hi : IsUnit (D.submatrix id u) := Matrix.linearIndependent_col_iff_isUnit.mp h
  have hr := (((Matrix.isUnit_iff_isUnit_det _).mp hi).map (Rat.castHom ℝ)).ne_zero
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hr
  exact hr

/-- A matrix of full row rank has a square block of independent columns. -/
lemma exists_column_basis {J : Type} [Fintype J] {r : ℕ} (D : Matrix (Fin r) J ℚ)
    (h : D.rank = r) : ∃ u : Fin r ↪ J, LinearIndependent ℚ (D.col ∘ u) := by
  obtain ⟨κ, f, hf, hspan, hi⟩ := exists_linearIndependent' ℚ D.col
  have : Fintype κ := Fintype.ofInjective f hf
  have hc : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hi, hspan, D.finrank_span_range_col, h]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨⟨f ∘ e, hf.comp e.injective⟩, hi.comp e e.injective⟩

end LazyWalk.Range
