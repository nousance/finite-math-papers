module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Dimension of the ambient code used for the ternary product bound. -/

namespace TernaryProduct

open Matrix Module

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Choose a minor attaining the rank, first choosing rows and then columns. -/
theorem full_minor {K : Type*} [Field K] (A : Matrix I J K) :
    ∃ (x : Fin A.rank → I) (y : Fin A.rank → J), (A.submatrix x y).det ≠ 0 := by
  classical
  obtain ⟨U, a, ha, sp, ind⟩ := exists_linearIndependent' K A.row
  let _ : Fintype U := Fintype.ofInjective a ha
  have hu : Fintype.card U = A.rank := by
    rw [← A.finrank_span_range_row, ← sp]
    exact linearIndependent_iff_card_eq_finrank_span.mp ind
  let e := Fintype.equivOfCardEq ((Fintype.card_fin A.rank).trans hu.symm)
  let x : Fin A.rank → I := a ∘ e
  let B := A.submatrix x id
  have hr : B.rank = A.rank := by
    have h : LinearIndependent K B.row := (linearIndependent_equiv e).mpr ind
    rw [← B.finrank_span_range_row]
    exact (linearIndependent_iff_card_eq_finrank_span.mp h).symm.trans (Fintype.card_fin _)
  obtain ⟨V, c, hc, sp', ind'⟩ := exists_linearIndependent' K B.col
  let _ : Fintype V := Fintype.ofInjective c hc
  have hv : Fintype.card V = A.rank := by
    rw [← hr, ← B.finrank_span_range_col, ← sp']
    exact linearIndependent_iff_card_eq_finrank_span.mp ind'
  let f := Fintype.equivOfCardEq ((Fintype.card_fin A.rank).trans hv.symm)
  let y : Fin A.rank → J := c ∘ f
  have h : LinearIndependent K (A.submatrix x y).col := (linearIndependent_equiv f).mpr ind'
  exact ⟨x, y, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp h)).ne_zero⟩

/-- A nonzero determinant after reduction comes from a nonzero real determinant. -/
theorem reduce_le (A : Matrix I J ℤ) :
    (A.map (Int.castRingHom (ZMod 3))).rank ≤ (A.map (Int.castRingHom ℝ)).rank := by
  classical
  let p := Int.castRingHom (ZMod 3)
  let q := Int.castRingHom ℝ
  obtain ⟨x, y, h⟩ := full_minor (A.map p)
  have hz : (A.submatrix x y).det ≠ 0 := by
    intro he
    apply h
    change (p.mapMatrix (A.submatrix x y)).det = 0
    rw [← p.map_det, he, map_zero]
  have hu : ((A.map q).submatrix x y).det ≠ 0 := by
    change (q.mapMatrix (A.submatrix x y)).det ≠ 0
    rw [← q.map_det]
    exact Int.cast_ne_zero.mpr hz
  have hr := (A.map q).rank_submatrix_le x y
  rw [Matrix.rank_of_det_ne_zero hu, Fintype.card_fin] at hr
  exact hr

end TernaryProduct
