module

public import Review.ExpansionProof.LinkEventDefs
public import Review.ExpansionProof.PartitionSupport

@[expose] public section

/-!
# Placing the rows of a signed copy system

Restriction to all active labels gives a fully active signed system.
Conversely any embedding of its labels into a matrix can be extended by
unrestricted coordinates. The equivalence holds for real rectangular arrays.
-/

noncomputable section
namespace FiniteMath.Boundary.Links

open Module Finset Core Expansion
open scoped Classical Matrix

variable {m n : ℕ}

namespace Motif

open Expansion.Partition Expansion.Place

variable {s k t : ℕ}

private theorem extend (e : Fin s ↪ Fin m) :
    ∃ k : ℕ, ∃ g : Fin s ⊕ Fin k ≃ Fin m, ∀ i, g (.inl i) = e i := by
  let L := Equiv.ofInjective e e.injective
  let R := (Fintype.equivFin {j : Fin m // j ∉ Set.range e}).symm
  exact ⟨_, (Equiv.sumCongr L R).trans (Equiv.sumCompl (· ∈ Set.range e)), fun _ => rfl⟩

private theorem join_mem (g : Fin s ⊕ Fin k ≃ Fin m) {U : Space s}
    (hu : U ∈ fullFamily s t) :
    join g U ⊤ ∈ (family m t).filter (fun V => (active V).card = s) := by
  obtain ⟨hU,ha⟩ := mem_filter.mp hu
  obtain ⟨hd,hc⟩ := family_iff.mp hU
  refine mem_filter.mpr ⟨family_iff.mpr ?_,?_⟩
  · rw [dim_join, finrank_top, finrank_pi, Fintype.card_fin, card_join, card_top, hc, pow_add]
    have := Place.size g
    exact ⟨by omega,rfl⟩
  · let f : Fin s ↪ Fin m := Function.Embedding.inl.trans g.toEmbedding
    have he : active (join g U ⊤) = univ.image f := by
      ext i
      obtain ⟨j,rfl⟩ := g.surjective i
      cases j with
      | inl j =>
        exact iff_of_true ((active_inl g U ⊤ j).mpr (by rw [ha]; exact mem_univ _))
          (mem_image_of_mem f (mem_univ j))
      | inr j =>
        apply iff_of_false
        · rw [active_inr]
          simp
        · intro h
          obtain ⟨l,-,hl⟩ := mem_image.mp h
          exact Sum.inl_ne_inr (g.injective (show g (.inl l) = g (.inr j) from hl))
    rw [he,card_image_of_injective _ f.injective,card_univ,Fintype.card_fin]

/-- Retaining only active coordinates is valid for every column of the
matrix at once, with one common choice of embedding. -/
theorem rows_at_iff (A : Matrix (Fin m) (Fin n) ℝ) (s t : ℕ) :
    (∃ V ∈ (family m t).filter (fun V => (active V).card = s),
      ∀ l, (fun i => A i l) ∈ V) ↔
      ∃ e : Fin s ↪ Fin m, ∃ U ∈ fullFamily s t, ∀ l, (fun i => A (e i) l) ∈ U := by
  constructor
  · rintro ⟨V,hV,h⟩
    obtain ⟨hv,ha⟩ := mem_filter.mp hV
    let e : Fin s ↪ Fin m := Function.Embedding.inl.trans (labels ha).toEmbedding
    have hs : shrink ha V ∈ family s t := by
      rw [← inflate_family ha, inflate_shrink ha V (Subset.refl _)]
      exact hv
    exact ⟨e,shrink ha V,mem_filter.mpr ⟨hs,active_shrink ha V rfl⟩,
      fun l => ⟨_,h l,rfl⟩⟩
  · rintro ⟨e,U,hU,h⟩
    obtain ⟨k,g,hg⟩ := extend e
    refine ⟨join g U ⊤,join_mem g hU,fun l => (mem_join g U ⊤).mpr ⟨?_,Submodule.mem_top⟩⟩
    have he : projLeft g (fun i => A i l) = (fun i => A (e i) l) := by
      funext i
      rw [projLeft_apply,hg]
    rw [he]
    exact h l

end Motif

end FiniteMath.Boundary.Links
end
