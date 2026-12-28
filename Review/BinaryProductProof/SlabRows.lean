module

public import Review.BinaryProductProof.Slab

@[expose] public section

/-! # Counting rows and columns up to sign

Distinct rows embed in the two orientations of the observed row types.
At equality every opposite orientation occurs. Reduced columns already
give one representative of each column type.
-/

noncomputable section
namespace SignProjection.Slab

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {M : Matrix I J ℝ}

omit [Fintype J] in
lemma row_pairs [Nonempty I] [Nonempty J] (sg : ∀ i j, IsSign (M i j))
    (inj : Function.Injective M.row) :
    Fintype.card I ≤ 2*Labels.count M ∧
      (Fintype.card I = 2*Labels.count M → ∀ i, ∃ t, ∀ j, M t j = -M i j) := by
  have read (i : I) (j : J) :
      M i j = turn (Labels.chosen M i).1 (M (Labels.chosen M i).2.out j) :=
    Labels.chosen_eq M i j
  have hi : Function.Injective (Labels.chosen M) := by
    intro i t h
    apply inj
    funext j
    change M i j = M t j
    rw [read i j, read t j, h]
  have size : Fintype.card (Bool × Labels.Types M) = 2*Labels.count M := by
    rw [Fintype.card_prod, Fintype.card_bool, Labels.count]
  refine ⟨(Fintype.card_le_of_injective _ hi).trans_eq size, ?_⟩
  intro full i
  have bij := (Fintype.bijective_iff_injective_and_card (Labels.chosen M)).mpr
    ⟨hi,full.trans size.symm⟩
  obtain ⟨t,ht⟩ := bij.2 (!(Labels.chosen M i).1, (Labels.chosen M i).2)
  refine ⟨t, fun j => ?_⟩
  apply sign_neg_of_ne (sg t j) (sg i j)
  rw [read t j, read i j, ht]
  have diff := (sg (Labels.chosen M i).2.out j).ne_neg
  cases (Labels.chosen M i).1
  · exact diff.symm
  · exact diff

omit [Fintype I] in
lemma col_types (col : Reduced M.col) : Labels.count M.transpose = Fintype.card J :=
  Labels.observed_size (M := M.transpose) (f := fun j => (false,j)) (g := fun i => (false,i))
    col (fun j => ⟨j,rfl⟩) (fun i => ⟨i,rfl⟩)

end SignProjection.Slab
