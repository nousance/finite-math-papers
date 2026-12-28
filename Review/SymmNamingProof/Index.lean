module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.GroupTheory.Index

@[expose] public section

/-! # The integer span of the rows of a nonsingular integer matrix has index `|det|`

Used in the proof of Lemma 7.4: `a_I = |det A_I|` is the index of the span of the rows
`I` of a lattice basis matrix and of the projection of the lattice to the coordinates `I`. -/

noncomputable section
namespace FiniteMath.SymmNaming

theorem index_rows {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (hM : M.det ≠ 0) :
    (Submodule.span ℤ (Set.range fun k => M k)).toAddSubgroup.index = M.det.natAbs := by
  have hli : LinearIndependent ℤ fun k => M k := Matrix.linearIndependent_rows_of_det_ne_zero hM
  set N := (Submodule.span ℤ (Set.range fun k => M k)).toAddSubgroup
  have hb := AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin d)) N (Module.Basis.span hli)
  rw [hb, Pi.basisFun_det_apply]
  congr 2
  ext k i
  exact congrFun (Module.Basis.coe_span_apply hli k) i

theorem index_cols {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (hM : M.det ≠ 0) :
    (Submodule.span ℤ (Set.range fun k i => M i k)).toAddSubgroup.index = M.det.natAbs := by
  have := index_rows M.transpose (by rwa [Matrix.det_transpose])
  rw [Matrix.det_transpose] at this
  exact this

theorem finiteIndex_rows {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (hM : M.det ≠ 0) :
    (Submodule.span ℤ (Set.range fun k => M k)).toAddSubgroup.FiniteIndex :=
  ⟨by rw [index_rows M hM]; exact Int.natAbs_ne_zero.mpr hM⟩

end FiniteMath.SymmNaming
