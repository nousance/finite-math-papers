module

public import FiniteMath.FiniteLaw.JSSPivotDefs

@[expose] public section

/-!
# Schur complements and independent minors

An invertible pivot of order r and any nonsingular minor of its
remainder concatenate to a nonsingular minor of the original matrix.
The selected rows and columns need not be prescribed orderings of
complements. In particular, the rank bound also applies to any
rectangle in the remainder.
-/

noncomputable section
namespace JSS

open Matrix

variable {K : Type} [Field K] {n r : ℕ}

def pivotRemainder (A : Matrix (Fin n) (Fin n) K) (i j : Fin r → Fin n) :
    Matrix (Fin n) (Fin n) K :=
  A - A.submatrix id j * (A.submatrix i j)⁻¹ * A.submatrix i id

theorem pivotRemainder_submatrix {I J : Type} (A : Matrix (Fin n) (Fin n) K)
    (i j : Fin r → Fin n) (e : I → Fin n) (f : J → Fin n) :
    (pivotRemainder A i j).submatrix e f =
      A.submatrix e f - A.submatrix e j * (A.submatrix i j)⁻¹ * A.submatrix i f := rfl

theorem pivotRemainder_transpose (A : Matrix (Fin n) (Fin n) K)
    (i j : Fin r → Fin n) :
    (pivotRemainder A i j)ᵀ = pivotRemainder Aᵀ j i := by
  simp only [pivotRemainder, transpose_sub, transpose_mul, transpose_nonsing_inv,
    transpose_submatrix, Matrix.mul_assoc]

theorem pivotRemainder_rows (A : Matrix (Fin n) (Fin n) K)
    (i j : Fin r → Fin n) (h : (A.submatrix i j).det ≠ 0) :
    (pivotRemainder A i j).submatrix i id = 0 := by
  rw [pivotRemainder_submatrix, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, sub_self]

theorem pivotRemainder_cols (A : Matrix (Fin n) (Fin n) K)
    (i j : Fin r → Fin n) (h : (A.submatrix i j).det ≠ 0) :
    (pivotRemainder A i j).submatrix id j = 0 := by
  rw [pivotRemainder_submatrix, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    Matrix.mul_one, sub_self]

theorem pivotRemainder_append {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin r → Fin n) (e f : I → Fin n)
    (h : (A.submatrix i j).det ≠ 0)
    (h' : ((pivotRemainder A i j).submatrix e f).det ≠ 0) :
    (A.submatrix (Sum.elim i e) (Sum.elim j f)).det ≠ 0 := by
  let := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr h)
  have hblock : A.submatrix (Sum.elim i e) (Sum.elim j f) =
      Matrix.fromBlocks (A.submatrix i j) (A.submatrix i f)
        (A.submatrix e j) (A.submatrix e f) := by
    ext (x|x) (y|y) <;> rfl
  rw [hblock, det_fromBlocks₁₁, invOf_eq_nonsing_inv, ← pivotRemainder_submatrix]
  exact mul_ne_zero h h'

theorem pivotRemainder_rank_le {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin r → Fin n) (e : I → Fin n) (f : J → Fin n)
    (h : (A.submatrix i j).det ≠ 0) :
    r + ((pivotRemainder A i j).submatrix e f).rank ≤ A.rank := by
  classical
  let M := (pivotRemainder A i j).submatrix e f
  obtain ⟨κ, c, hc, hsc, hlic⟩ := exists_linearIndependent' K M.col
  let := Fintype.ofInjective c hc
  have hcard : Fintype.card κ = M.rank := by
    rw [← M.finrank_span_range_col, ← hsc]
    exact linearIndependent_iff_card_eq_finrank_span.mp hlic
  let N := M.submatrix id c
  have hN : N.rank = M.rank := by
    rw [← N.finrank_span_range_col, ← M.finrank_span_range_col, ← hsc]
    rfl
  obtain ⟨ρ, a, ha, hsa, hlia⟩ := exists_linearIndependent' K N.row
  let := Fintype.ofInjective a ha
  have heq : Fintype.card κ = Fintype.card ρ := by
    rw [hcard, ← hN, ← N.finrank_span_range_row, ← hsa]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hlia).symm
  let p := Fintype.equivOfCardEq heq
  let B := M.submatrix (a ∘ p) c
  have hli : LinearIndependent K B.row := hlia.comp p p.injective
  have hdet : B.det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hli)).ne_zero
  have hbig := pivotRemainder_append A i j (e ∘ a ∘ p) (f ∘ c) h hdet
  have hr := (rank_of_det_ne_zero hbig).symm.le.trans (rank_submatrix_le _ _ _)
  rw [Fintype.card_sum, Fintype.card_fin, hcard] at hr
  exact hr

theorem pivotRows_rank_le {I : Type} (A : Matrix (Fin n) (Fin n) K)
    (i j : Fin r → Fin n) (e : I → Fin n)
    (h : ∀ x y, pivotRemainder A i j (e x) y = 0) :
    (A.submatrix e id).rank ≤ r := by
  have he : (pivotRemainder A i j).submatrix e id = 0 := Matrix.ext h
  rw [pivotRemainder_submatrix, sub_eq_zero] at he
  rw [he]
  exact (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans (Fintype.card_fin r).le)

end JSS
