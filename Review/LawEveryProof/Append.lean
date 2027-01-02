module

public import Review.LawEveryProof.Rows

@[expose] public section

/-!
# Rectangles: the upper bound for `m` by `n` matrices follows from that for square matrices

Append `n - m` independent rows. This raises the rank by at most `n - m`.
-/

noncomputable section
namespace FiniteMath.LawEvery
open Finset Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- The rows below the first `m` raise the rank by at most their number. -/
theorem rank_le_top_add {m l n : ℕ} (h : m ≤ l) (M : Matrix (Fin l) (Fin n) F) :
    M.rank ≤ (M.submatrix (Fin.castLE h) id).rank + (l - m) := by
  let b : Fin (l - m) → Fin n → F := fun i => M ⟨m + i, by omega⟩
  have hspan : Submodule.span F (Set.range M.row) ≤
      Submodule.span F (Set.range (M.submatrix (Fin.castLE h) id).row) ⊔ Submodule.span F (Set.range b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val < m
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · refine Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i - m, by omega⟩, ?_⟩)
      exact congrArg M (Fin.ext (show m + (i.val - m) = i.val by omega))
  have h1 := (Submodule.finrank_mono hspan).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [finrank_span_range_row, finrank_span_range_row] at h1
  have h2 := finrank_range_le_card (R := F) b
  rw [Set.finrank, Fintype.card_fin] at h2
  omega

/-- The tail for `m ≤ n` rows is at most that for `n` rows. -/
theorem tail_le_square (a : ι → F) (w : ι → ℝ) (hw : ∀ s, 0 < w s) (hs : ∑ s, w s = 1) (m n k : ℕ) (hmn : m ≤ n) :
    tail a w m n k ≤ tail a w n n k := by
  rw [tail_eq_mass, tail_eq_mass, ← mass_submatrix (I := Fin n) w hw hs (Fin.castLEEmb hmn)]
  refine mass_mono w (fun s => (hw s).le) fun X hX => ?_
  have h := rank_le_top_add hmn (X.map a)
  have h' : ((X.map a).submatrix (Fin.castLE hmn) id).rank + k ≤ m := hX
  omega

end FiniteMath.LawEvery
