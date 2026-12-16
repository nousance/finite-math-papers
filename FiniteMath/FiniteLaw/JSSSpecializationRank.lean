module

public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Rank under specialization

A field-valued specialization of a domain can destroy a nonzero minor.
It cannot create one from a zero minor. The matrix sizes are unrestricted.
-/

namespace JSS

open Matrix

/-- Compare two realizations of a matrix over a common commutative ring.
Only the realization on the right needs to be faithful. -/
theorem rank_specialization_le {R K L m n : Type*}
    [CommRing R] [Field K] [Field L] [Fintype m] [Fintype n]
    (A : Matrix m n R) (f : R →+* K) (g : R →+* L) (hg : Function.Injective g) :
    (A.map f).rank ≤ (A.map g).rank := by
  classical
  let M := A.map f
  obtain ⟨κ, c, hc, hsc, hlic⟩ := exists_linearIndependent' K M.col
  let := Fintype.ofInjective c hc
  have hcard : Fintype.card κ = M.rank := by
    rw [← M.finrank_span_range_col, ← hsc]
    exact linearIndependent_iff_card_eq_finrank_span.mp hlic
  let N := M.submatrix id c
  have hN : N.rank = M.rank := by
    rw [← N.finrank_span_range_col, ← M.finrank_span_range_col, ← hsc]
    rfl
  obtain ⟨ρ, r, hr, hsr, hlir⟩ := exists_linearIndependent' K N.row
  let := Fintype.ofInjective r hr
  have heq : Fintype.card κ = Fintype.card ρ := by
    rw [hcard, ← hN, ← N.finrank_span_range_row, ← hsr]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hlir).symm
  let e := Fintype.equivOfCardEq heq
  let B := A.submatrix (r ∘ e) c
  have hli : LinearIndependent K (B.map f).row := hlir.comp e e.injective
  have hdet : f B.det ≠ 0 := by
    rw [f.map_det, RingHom.mapMatrix_apply]
    exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hli)).ne_zero
  have hdet' : ((A.map g).submatrix (r ∘ e) c).det ≠ 0 := by
    change (g.mapMatrix B).det ≠ 0
    rw [← g.map_det]
    intro h
    have hzero : B.det = 0 := hg (h.trans (map_zero g).symm)
    exact hdet (by rw [hzero, map_zero])
  calc
    (A.map f).rank = Fintype.card κ := hcard.symm
    _ = ((A.map g).submatrix (r ∘ e) c).rank := (rank_of_det_ne_zero hdet').symm
    _ ≤ (A.map g).rank := rank_submatrix_le _ _ _

end JSS
