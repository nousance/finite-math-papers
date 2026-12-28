module

public import Review.BinaryProductProof.Spectrum

@[expose] public section

/-!
# The unique small deletion witness

If two deletions leave sufficiently many common rows, those rows span
the hyperplane left by either rank drop. Deleting the intersection then
also lowers rank. An inclusion-minimal deletion must therefore be
contained in every other such deletion.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Module Hierarchy
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℝ}
    {h : ℕ} {E F : Finset I}

private lemma drops_iff_dim :
    Drops A E ↔ dim (Eᶜ.image A.row) < A.rank := by
  have eq : Set.range (remaining A E).row = (Eᶜ.image A.row : Set (J → ℝ)) := by
    ext f
    constructor
    · rintro ⟨i,rfl⟩
      exact mem_image.mpr ⟨i.val,i.property,rfl⟩
    · intro hf
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [Drops,← Matrix.finrank_span_range_row,eq]
  rfl

private lemma retained_le (A : Matrix I J ℝ) (sub : E ⊆ F) :
    space (Fᶜ.image A.row) ≤ space (Eᶜ.image A.row) :=
  Submodule.span_mono (coe_subset.mpr (image_mono A.row (compl_le_compl sub)))

private lemma drops_inter (p : High A h) (dE : Drops A E) (dF : Drops A F)
    (few : H h + 2*(#E+#F) < 2*Fintype.card I) : Drops A (E ∩ F) := by
  have common : h ≤ dim ((E ∪ F)ᶜ.image A.row) := by
    by_contra! small
    have cap := (retained_signs A p.signs p.row (E ∪ F)ᶜ).trans
      (Nat.pow_le_pow_right (show 0 < 2 by decide)
        (show dim ((E ∪ F)ᶜ.image A.row) ≤ h-1 by omega))
    have := card_compl_add_card (E ∪ F)
    have := card_union_le E F
    unfold H at few
    omega
  have low : dim (Fᶜ.image A.row) ≤ h := by
    have hF := drops_iff_dim.mp dF
    rw [p.rank] at hF
    exact Nat.le_of_lt_succ hF
  have eq := Submodule.eq_of_le_of_finrank_le (retained_le A (subset_union_right : F ⊆ E ∪ F))
    (low.trans common)
  have sub : space (Fᶜ.image A.row) ≤ space (Eᶜ.image A.row) := by
    rw [← eq]
    exact retained_le A subset_union_left
  have same : space ((E ∩ F)ᶜ.image A.row) = space (Eᶜ.image A.row) := by
    rw [compl_inf,image_union,space,coe_union,Submodule.span_union]
    exact sup_eq_left.mpr sub
  rw [drops_iff_dim,dim,same]
  exact drops_iff_dim.mp dE

/-- Among deletions with sufficiently many common survivors, lowering
rank is equivalent to removing all rows of the minimal witness. -/
theorem decisive (p : High A h) (best : Minimal A E) (F : Finset I)
    (few : H h + 2*(#E+#F) < 2*Fintype.card I) : Drops A F ↔ E ⊆ F := by
  constructor
  · intro dF
    by_contra miss
    exact best.2 (E ∩ F) ⟨inter_subset_left,fun sub => miss (sub.trans inter_subset_right)⟩
      (drops_inter p best.1 dF few)
  · intro sub
    exact drops_iff_dim.mpr ((Submodule.finrank_mono (retained_le A sub)).trans_lt
      (drops_iff_dim.mp best.1))

end SignProjection.Spectrum
