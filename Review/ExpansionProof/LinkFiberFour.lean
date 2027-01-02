module

public import Review.ExpansionProof.LinkFiberDefs
public import Review.ExpansionProof.LinkFiberSum

@[expose] public section

/-! # A rank-four square with no signed copy on either side -/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Expansion
open scoped Classical Matrix

/-- Each column starts with a balanced four-letter word and ends in +1.
Five different balanced words are used. -/
def fourBoard : SignArray 5 5 :=
  ![![true, true, true, false, false],
    ![true, false, false, true, true],
    ![false, true, false, true, false],
    ![false, false, true, false, true],
    ![true, true, true, true, true]]

theorem four_minor :
    ((signMatrix fourBoard).submatrix ![0,1,2,4] ![0,1,2,3]).det = 8 := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j =>
    if fourBoard (![0,1,2,4] i) (![0,1,2,3] j) then 1 else -1
  have he : (signMatrix fourBoard).submatrix ![0,1,2,4] ![0,1,2,3] =
      M.map (fun z => (z : ℝ)) := by
    ext i j
    simp only [signMatrix, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply, M]
    split <;> norm_num
  have hd : M.det = 8 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three]
    decide +kernel
  rw [he, ← Int.cast_det, hd]
  norm_num

theorem four_rank : (signMatrix fourBoard).rank = 4 := by
  have hl := Matrix.rank_submatrix_le (signMatrix fourBoard) ![0,1,2,4] ![0,1,2,3]
  rw [Matrix.rank_of_det_ne_zero (four_minor.trans_ne (by norm_num)), Fintype.card_fin] at hl
  have hs : (signMatrix fourBoard).rank ≠ 5 := by
    intro he
    have hi : LinearIndependent ℝ (signMatrix fourBoard).row := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
        Matrix.finrank_span_range_row, Fintype.card_fin, he]
    let u : Fin 5 → ℝ := ![1,1,1,1,0]
    have hz : ∑ i, u i • (signMatrix fourBoard).row i = 0 := by
      funext j
      rw [Fin.sum_univ_five]
      fin_cases j <;> norm_num [u, Matrix.row_apply, signMatrix, fourBoard]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hi u hz 0)
  have hu := Matrix.rank_le_height (signMatrix fourBoard)
  omega

/-- A signed copy system with positive defect must repeat a row up to sign.
For rows with a common sign somewhere, the relative sign would have to be +1. -/
theorem miss_of_separated {m n k : ℕ} (x : SignArray m n)
    (hx : ∀ i j, i ≠ j → (∃ a, x i a ≠ x j a) ∧ (∃ b, x i b = x j b)) :
    ¬ hits (Partition.family m (k+1)) (signMatrix x) := by
  rintro ⟨V, hv, hf⟩
  obtain ⟨l, C, hl, rfl⟩ := Partition.mem_family.mp hv
  have hinv : Function.LeftInverse C.rep C.block := by
    intro i
    by_contra h
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx i (C.rep (C.block i)) (Ne.symm h)
    have hs (j) : Core.sign (x i j) =
        Core.sign (C.orient i) * Core.sign (x (C.rep (C.block i)) j) :=
      C.mem_iff.mp (hf j) i
    have ho : Core.sign (C.orient i) = 1 := by
      apply mul_right_cancel₀ (Core.sign_ne_zero (x (C.rep (C.block i)) b))
      rw [one_mul, ← hs, hb]
    have he := hs a
    rw [ho, one_mul] at he
    exact ha (FiniteMath.Review.ExpansionGeometry.sign_injective he)
  have hc := Fintype.card_le_of_injective _ hinv.injective
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  omega

theorem four_miss :
    ∃ x : SignArray 5 5, (signMatrix x).rank = 4 ∧
      ¬ hits (Partition.family 5 1) (signMatrix x) ∧
      ¬ hits (Partition.family 5 1) (signMatrix x)ᵀ :=
  ⟨fourBoard, four_rank, miss_of_separated fourBoard (by decide +kernel),
    miss_of_separated (fun i j => fourBoard j i) (by decide +kernel)⟩

end FiniteMath.Boundary.Links.Fiber
end
