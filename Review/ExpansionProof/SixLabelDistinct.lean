module

public import Mathlib.Data.Fintype.CardEmbedding
public import Review.ExpansionProof.SixLabelReduced

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Counting distinct projective columns

Imposing injectivity in the column count changes the initial number
of maps to a descending factorial. The inclusion-exclusion steps and
the multiplicity of each row basis are unchanged.
-/

theorem injective_sdiff (s t : Finset (Fin m → Ray)) (h : t ⊆ s) :
    ((s \ t).filter Injective).card =
      (s.filter Injective).card - (t.filter Injective).card := by
  have he : (s \ t).filter Injective = s.filter Injective \ t.filter Injective := by
    ext f
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [he, card_sdiff_of_subset (filter_subset_filter _ h)]

theorem injections_empty_cover (m : ℕ) (s : Finset Ray) :
    ((coverings m s ∅).filter Injective).card = s.card.descFactorial m := by
  let f : (Fin m ↪ ↥s) → Fin m → Ray := fun g j => (g j).val
  have hi : Injective f :=
    fun _ _ h => Embedding.ext fun j => Subtype.ext (congrFun h j)
  have he : (coverings m s ∅).filter Injective = univ.image f := by
    ext g
    rw [mem_filter, mem_coverings, image_subset_iff, mem_image]
    constructor
    · rintro ⟨⟨hs,-⟩,hg⟩
      exact ⟨⟨fun j => ⟨g j, hs j (mem_univ _)⟩,
        fun _ _ h => hg (congrArg Subtype.val h)⟩,mem_univ _,rfl⟩
    · rintro ⟨g,-,rfl⟩
      exact ⟨⟨fun j _ => (g j).property, empty_subset _⟩,
        fun _ _ h => g.injective (Subtype.ext h)⟩
  rw [he, card_image_of_injective _ hi, card_univ, Fintype.card_embedding_eq,
    Fintype.card_coe, Fintype.card_fin]

def injectiveHits (m : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n.descFactorial m
  | k+1, n => injectiveHits m k n - injectiveHits m k (n-1)

theorem injective_coverings_card (m : ℕ) {s t : Finset Ray} (h : t ⊆ s) :
    ((coverings m s t).filter Injective).card = injectiveHits m t.card s.card := by
  induction t using Finset.induction_on generalizing s with
  | empty => rw [card_empty, injections_empty_cover, injectiveHits]
  | @insert p t hp ih =>
    obtain ⟨hs,ht⟩ := insert_subset_iff.mp h
    rw [cover_insert, injective_sdiff _ _ (coverings_mono (erase_subset _ _)),
      ih ht, ih (subset_erase.mpr ⟨ht,hp⟩), card_insert_of_notMem hp,
      card_erase_of_mem hs, injectiveHits]

theorem injective_oneSide_card (m : ℕ) (b : Bool) :
    ((oneSide m b).filter Injective).card =
      injectiveHits m 4 8 - injectiveHits m 4 4 := by
  rw [oneSide, injective_sdiff _ _ (coverings_mono (subset_univ _)),
    injective_coverings_card _ (subset_univ _), injective_coverings_card _ Subset.rfl,
    parity_card, ray_card]

theorem injective_sides_card (m : ℕ) :
    ((oneSide m false ∪ oneSide m true).filter Injective).card =
      2 * (injectiveHits m 4 8 - injectiveHits m 4 4) - injectiveHits m 8 8 := by
  have he : (oneSide m false).filter Injective ∩ (oneSide m true).filter Injective =
      (coverings m univ univ).filter Injective := by
    rw [← both_sides]
    ext
    simp only [mem_filter, mem_inter]
    tauto
  rw [filter_union, card_union, he, injective_oneSide_card, injective_oneSide_card,
    injective_coverings_card _ Subset.rfl, ray_card, two_mul]

theorem reduced_count (m : ℕ) :
    ((fourSpaces m).filter Reduced).card * 384 =
      (2 * (injectiveHits m 4 8 - injectiveHits m 4 4) - injectiveHits m 8 8) * 2 ^ m := by
  have h : (((oneSide m false ∪ oneSide m true).filter Injective) ×ˢ
      (univ : Finset (Fin m → Bool))).card = (reducedArrays m).card := by
    apply card_equiv (assemble m)
    intro z
    rw [mem_product, mem_filter, mem_sides, reducedArrays, mem_filter, arrays, mem_filter,
      rays_assemble, ray_assemble]
    simp
  rw [card_product, injective_sides_card, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, reducedArrays_card] at h
  exact h.symm

end FourCube

end FiniteMath.Boundary.Expansion.Sixth
end
