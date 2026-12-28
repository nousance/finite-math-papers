module

public import FiniteMath.ExactWalk.Partition

@[expose] public section

/-!
# Two bases separated by a count of columns

A spanning block supplies a basis by itself. Extend an independent
part of a disjoint second block to another basis. Every column kept
from that second block forces a column of the first basis to be absent.
-/

noncomputable section
namespace LazyWalk.Exact
open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t r d : ℕ}

private lemma vector_count {v : J → Fin t → ℚ} {S : Set J}
    (hs : LinearIndepOn ℚ v S) :
    Module.finrank ℚ (Submodule.span ℚ (v '' S)) = Fintype.card S := by
  rw [Set.image_eq_range]
  exact finrank_span_eq_card hs

private lemma ordered_basis {v : J → Fin t → ℚ} {S : Set J}
    (hs : LinearIndepOn ℚ v S) (ht : Submodule.span ℚ (v '' S) = ⊤) :
    ∃ u : Fin t ↪ J, Set.range u = S ∧ LinearIndependent ℚ (v ∘ u) := by
  have hc := vector_count hs
  rw [ht, finrank_top, Module.finrank_pi, Fintype.card_fin] at hc
  let e := (Fintype.equivFinOfCardEq hc.symm).symm
  let u : Fin t ↪ J := ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩
  have h : Set.range u = S := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact (e j).property
    · intro hi
      obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      exact ⟨j,congrArg Subtype.val hj⟩
  exact ⟨u,h,(linearIndepOn_range_iff u.injective v).mp (h.symm ▸ hs)⟩

lemma exposed_lower_of_subset (u v : Fin t ↪ J) (S : Set J)
    (hS : S ⊆ Set.range v) (hu : Disjoint S (Set.range u)) :
    2 * Fintype.card S ≤ (exposed u v).card := by
  let U := univ.map u
  let V := univ.map v
  have hu' (i : J) : i ∈ U ↔ i ∈ Set.range u := by simp [U,Set.mem_range]
  have hv' (i : J) : i ∈ V ↔ i ∈ Set.range v := by simp [V,Set.mem_range]
  have he : exposed u v = (U \ V) ∪ (V \ U) := by
    ext i
    simp only [exposed,mem_filter,mem_univ,true_and,mem_union,mem_sdiff,hu',hv']
    tauto
  have hd : Disjoint (U \ V) (V \ U) := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  have hcard : (U \ V).card = (V \ U).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (by simp [U,V])
  let i : ↥S → ↥(V \ U) := fun x =>
    ⟨x.val, mem_sdiff.mpr ⟨(hv' _).mpr (hS x.property),
      fun hin => Set.disjoint_left.mp hu x.property ((hu' _).mp hin)⟩⟩
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun z : ↥(V \ U) => z.val) h)
  have hc := Fintype.card_le_of_injective i hi
  rw [Fintype.card_coe] at hc
  rw [he,card_union_of_disjoint hd,hcard]
  omega

theorem separated_rational_bases (v : J → Fin t → ℚ) (E F : Set J)
    (hdis : Disjoint E F) (hE : Submodule.span ℚ (v '' E) = ⊤)
    (hF : r ≤ Module.finrank ℚ (Submodule.span ℚ (v '' F)) + d) :
    ∃ u w : Fin t ↪ J, LinearIndependent ℚ (v ∘ u) ∧ LinearIndependent ℚ (v ∘ w) ∧
      2*r ≤ (exposed u w).card + 2*d := by
  have h₀ := linearIndepOn_empty ℚ v
  let U := h₀.extend (Set.empty_subset E)
  let S := h₀.extend (Set.empty_subset F)
  have hs : LinearIndepOn ℚ v S := h₀.linearIndepOn_extend _
  have hc : r ≤ Fintype.card S + d := by
    rw [← vector_count hs]
    rw [h₀.span_image_extend_eq_span_image (Set.empty_subset F)]
    exact hF
  have hleft : Submodule.span ℚ (v '' U) = ⊤ :=
    (h₀.span_image_extend_eq_span_image _).trans hE
  obtain ⟨u,hu,hui⟩ := ordered_basis (h₀.linearIndepOn_extend _) hleft
  have hall : Submodule.span ℚ (v '' Set.univ) = ⊤ := by
    apply top_unique
    rw [← hE]
    exact Submodule.span_mono (Set.image_mono (Set.subset_univ _))
  let T := hs.extend (Set.subset_univ _)
  have hright : Submodule.span ℚ (v '' T) = ⊤ :=
    (hs.span_image_extend_eq_span_image _).trans hall
  obtain ⟨w,hw,hwi⟩ := ordered_basis (hs.linearIndepOn_extend _) hright
  have hsub : S ⊆ Set.range w := by rw [hw]; exact hs.subset_extend _
  have hsep : Disjoint S (Set.range u) := by
    rw [hu]
    exact hdis.symm.mono (h₀.extend_subset _) (h₀.extend_subset _)
  have hcount := exposed_lower_of_subset u w S hsub hsep
  exact ⟨u,w,hui,hwi,by omega⟩

end LazyWalk.Exact
