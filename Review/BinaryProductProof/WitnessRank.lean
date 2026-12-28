module

public import Review.BinaryProductProof.Deletion

@[expose] public section

/-!
# A rank certificate after deleting rows

On the rows where two columns agree, a large sign section still
spans the hyperplane. Any surviving disagreement adds a dimension.
-/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
lemma retained_signs (M : Matrix I J ℝ) (hs : ∀ i j, IsSign (M i j))
    (hr : Reduced M.row) (S : Finset I) :
    2*#S ≤ 2^dim (S.image M.row) := by
  let B := S.image M.row
  let C := B ∪ B.image Neg.neg
  have eq : #B = #S := by
    apply card_image_of_injective
    intro i j e
    exact hr.1 i j (congrFun e)
  have disjoint : Disjoint B (B.image Neg.neg) := by
    apply disjoint_left.mpr
    intro f hf hn
    obtain ⟨g,hg,h⟩ := mem_image.mp hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    obtain ⟨j,_,rfl⟩ := mem_image.mp hg
    exact hr.2 i j (congrFun h.symm)
  have many : #C = 2*#S := by
    unfold C
    rw [card_union_of_disjoint disjoint,card_image_of_injective _ neg_injective,eq,two_mul]
  have signs : Signs B := by
    intro f hf j
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact hs i j
  have both : Signs C := by
    intro f hf j
    rcases mem_union.mp hf with mem|mem
    · exact signs f mem j
    obtain ⟨g,hg,rfl⟩ := mem_image.mp mem
    exact (signs g hg j).neg
  have sub : space C ≤ space B := by
    apply Submodule.span_le.mpr
    intro f hf
    rcases mem_union.mp hf with mem|mem
    · exact Submodule.subset_span mem
    obtain ⟨g,hg,rfl⟩ := mem_image.mp mem
    exact (space B).neg_mem (Submodule.subset_span hg)
  rw [← many]
  exact (col_bound both).trans (Nat.pow_le_pow_right (by decide) (Submodule.finrank_mono sub))

lemma agreement_rank (M : Matrix I J ℝ) (S E : Finset I) (sub : S ⊆ Eᶜ)
    (u v : J) (same : ∀ i ∈ S, M i u = M i v)
    (diff : ∃ i ∈ Eᶜ, M i u ≠ M i v) :
    dim (S.image M.row) <
      (M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id).rank := by
  let N := M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id
  let W := space (S.image M.row)
  have le : W ≤ Submodule.span ℝ (Set.range N.row) := by
    apply Submodule.span_mono
    intro f hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    exact ⟨⟨i,sub hi⟩,rfl⟩
  have onW : ∀ w ∈ W, w u = w v := by
    intro w hw
    change w ∈ Submodule.span ℝ (S.image M.row : Set (J → ℝ)) at hw
    induction hw using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
      exact same i hi
    | zero => rfl
    | add f g _ _ a b => simp only [Pi.add_apply,a,b]
    | smul a f _ h => simp only [Pi.smul_apply,h]
  obtain ⟨i,hi,ne⟩ := diff
  have lt : W < Submodule.span ℝ (Set.range N.row) := by
    refine lt_of_le_of_ne le (fun eq => ?_)
    have mem : N.row ⟨i,hi⟩ ∈ W := by
      rw [eq]
      exact Submodule.subset_span (Set.mem_range_self _)
    exact ne (onW _ mem)
  exact (Submodule.finrank_lt_finrank_of_lt lt).trans_eq N.finrank_span_range_row

theorem survival_certificate (M : Matrix I J ℝ) (hs : ∀ i j, IsSign (M i j))
    (hr : Reduced M.row) (h l : ℕ) (pos : 0 < l) (upper : M.rank ≤ h+1)
    (u v : J) (A : Finset I) (same : ∀ i ∈ A, M i u = M i v)
    (diff : ∀ i ∉ A, M i u ≠ M i v)
    (many : 2^(h-1)+2*(l-1) < 2*#A) (keep : l + #A ≤ Fintype.card I) :
    M.rank = h+1 ∧ Survives M l := by
  suffices all : ∀ E : Finset I, #E < l →
      M.rank = h+1 ∧ (M.submatrix (Subtype.val : ↥(Eᶜ : Finset I) → I) id).rank = M.rank from
    ⟨(all ∅ (by simpa using pos)).1,fun E e => (all E e).2⟩
  intro E he
  have bound := retained_signs M hs hr (A \ E)
  have large : h ≤ dim ((A \ E).image M.row) := by
    by_contra! no
    have le := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show dim ((A \ E).image M.row) ≤ h-1 by omega)
    have s : #A ≤ #(A \ E)+#E := card_le_card_sdiff_add_card
    omega
  have sub : A \ E ⊆ Eᶜ := fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
  have count := card_compl_add_card A
  obtain ⟨w,hw,rem⟩ := exists_mem_notMem_of_card_lt_card (show #E < #Aᶜ by omega)
  have low := agreement_rank M (A \ E) E sub u v (fun i hi => same i (sdiff_subset hi))
    ⟨w,mem_compl.mpr rem,diff w (mem_compl.mp hw)⟩
  have le := M.rank_submatrix_le (Subtype.val : ↥(Eᶜ : Finset I) → I) id
  omega

end SignProjection
