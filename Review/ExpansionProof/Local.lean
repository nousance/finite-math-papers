module

public import Review.ExpansionProof.LocalPivot

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter
open scoped Classical

variable {m l t a b s s' : ℕ}

/-- A short dependent head in an unlocalized sample yields a smaller
unlocalized sample and a finite prediction of the deleted row. The row
and column budgets are the original budgets at the reduced deficits. -/
theorem local_extract {x : Sample (m+1) l} (ha : 1 ≤ a)
    (hx : unlocalized t a b s x) (hs : rowLocal 1 s x) :
    2 ≤ a ∧ ∃ (i : Fin (m+1)) (w : Fin s → Fin (m+1)) (f : Word s → Fin 3),
      unlocalized t (a-1) b s (dropRow i x) ∧
        transpose x i = forecast i w f (dropRow i x) := by
  have ha' : a ≠ 1 := by
    rintro rfl
    exact hx.2.1 hs
  obtain ⟨i, I, hsize, hi, hp⟩ := local_pivot hs
  obtain ⟨w, f, hf⟩ := local_forecast (show I.card ≤ s by omega) hi hp
  refine ⟨by omega, i, w, f, ⟨?_, ?_, ?_⟩, hf⟩
  · exact (Matrix.rank_submatrix_le (realMat x) i.succAbove id).trans hx.1
  · intro hd
    have h := local_restore hsize hi hp hd
    rw [Nat.sub_add_cancel ha] at h
    exact hx.2.1 h
  · exact mt (local_restore_cols hi hp) hx.2.2

end FiniteMath.Boundary
end
