module

public import Review.ExpansionProof.LocalDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Finset Filter
open scoped Classical

variable {m l t a b s s' : ℕ}

open Module

/-- Span in the ambient space of complete rows. -/
def localSpan (x : Sample m l) (I : Finset (Fin m)) : Submodule ℝ (Fin l → ℝ) :=
  Submodule.span ℝ ((realMat x).row '' (I : Set (Fin m)))

theorem localSpan_rank (x : Sample m l) (I : Finset (Fin m)) :
    finrank ℝ (localSpan x I) = ((realMat x).submatrix (fun i : ↥I => i.val) id).rank := by
  rw [← Matrix.finrank_span_range_row, localSpan, ← Set.range_domRestrict]
  rfl

theorem rowLocal_iff_finrank (x : Sample m l) :
    rowLocal a s x ↔ ∃ I : Finset (Fin m), I.card ≤ a * s ∧
      finrank ℝ (localSpan x I) + a ≤ I.card := by
  simp only [rowLocal, localSpan_rank]

/-- One row is determined by fewer than s other rows. This includes the
case of a zero row determined by the empty set. -/
theorem local_pivot {x : Sample m l} (hs : rowLocal 1 s x) :
    ∃ (i : Fin m) (I : Finset (Fin m)), I.card + 1 ≤ s ∧ i ∉ I ∧
      (realMat x).row i ∈ localSpan x I := by
  obtain ⟨J, hJ, hd⟩ := hs
  rw [one_mul] at hJ
  let B := (realMat x).submatrix (fun i : ↥J => i.val) id
  have h : ¬ LinearIndependent ℝ B.row := by
    intro hi
    have he : B.rank = J.card := hi.rank_matrix.trans (Fintype.card_coe J)
    change B.rank + 1 ≤ J.card at hd
    omega
  rw [linearIndependent_iff_notMem_span] at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i.val, J.erase i.val, ?_, notMem_erase _ _, ?_⟩
  · rw [card_erase_add_one i.property]
    exact hJ
  · refine Submodule.span_mono ?_ hi
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j.val, mem_erase.mpr ⟨fun hji => hj.2 (Subtype.ext hji), j.property⟩, rfl⟩

private theorem localSpan_union (x : Sample m l) (J I : Finset (Fin m)) :
    finrank ℝ (localSpan x (J ∪ I)) ≤ finrank ℝ (localSpan x J) + I.card := by
  have hsup : localSpan x (J ∪ I) = localSpan x J ⊔ localSpan x I := by
    rw [localSpan, coe_union, Set.image_union, Submodule.span_union]
    rfl
  have hi : finrank ℝ (localSpan x I) ≤ I.card := by
    rw [localSpan_rank, ← Fintype.card_coe I]
    exact Matrix.rank_le_card_height _
  rw [hsup]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (localSpan x J) (localSpan x I)
  omega

/-- Enlarging a head never decreases its defect, including when the new
labels overlap the old head. -/
theorem local_defect_mono {x : Sample m l} {J K : Finset (Fin m)} (h : J ⊆ K)
    (hd : finrank ℝ (localSpan x J) + a ≤ J.card) :
    finrank ℝ (localSpan x K) + a ≤ K.card := by
  have hr := localSpan_union x J (K \ J)
  rw [union_sdiff_of_subset h] at hr
  have hc := card_sdiff_add_card_eq_card h
  omega

theorem localSpan_drop (x : Sample (m+1) l) (i : Fin (m+1)) (J : Finset (Fin m)) :
    localSpan (dropRow i x) J = localSpan x (J.image i.succAbove) := by
  rw [localSpan, localSpan, coe_image, Set.image_image]
  rfl

/-- A retained row witness extends across the deleted pivot. -/
theorem local_restore {x : Sample (m+1) l} {i : Fin (m+1)} {I : Finset (Fin (m+1))}
    (hsize : I.card + 1 ≤ s) (hi : i ∉ I)
    (hp : (realMat x).row i ∈ localSpan x I)
    (hd : rowLocal a s (dropRow i x)) :
    rowLocal (a+1) s x := by
  obtain ⟨J, hj, hr⟩ := (rowLocal_iff_finrank _).mp hd
  let J' := J.image i.succAbove
  let K := J' ∪ I
  have hcard : J'.card = J.card := card_image_of_injective _ Fin.succAbove_right_injective
  have hmem : i ∉ K := by
    simp [K, J', hi, Fin.succAbove_ne]
  have hspan : localSpan x (insert i K) = localSpan x K := by
    rw [localSpan, coe_insert, Set.image_insert_eq, localSpan]
    apply Submodule.span_insert_eq_span
    have hIK : (I : Set (Fin (m+1))) ⊆ (K : Set (Fin (m+1))) :=
      show I ⊆ J' ∪ I from subset_union_right
    exact (Submodule.span_mono (R := ℝ) (Set.image_mono (f := (realMat x).row) hIK)) hp
  rw [localSpan_drop, ← hcard] at hr
  refine (rowLocal_iff_finrank _).mpr ⟨insert i K, ?_, ?_⟩
  · rw [card_insert_of_notMem hmem, Nat.succ_mul]
    have : K.card ≤ J'.card + I.card := card_union_le _ _
    omega
  · rw [hspan, card_insert_of_notMem hmem, ← Nat.add_assoc]
    exact Nat.succ_le_succ (local_defect_mono (show J' ⊆ K from subset_union_left) hr)

end FiniteMath.Boundary
end
