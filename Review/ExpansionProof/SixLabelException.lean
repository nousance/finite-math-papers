module

public import Review.ExpansionProof.SixLabelZero

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Count the labelled arrays permitting one zero

The exceptional label and its column are unique. On removing the label
we obtain an arbitrary surjection onto a single parity class. Repetitions
among those four ordinary columns are allowed.
-/

def exceptional (m : ℕ) (b : Bool) : Finset (Fin m → Ray) :=
  univ.filter fun f => (∀ k, (b,k) ∈ univ.image f) ∧
    ∃ i, (f i).1 = !b ∧ ∀ j, j ≠ i → (f j).1 = b

theorem mem_exceptional {b : Bool} {f : Fin m → Ray} :
    f ∈ exceptional m b ↔ (∀ k, (b,k) ∈ univ.image f) ∧
      ∃ i, (f i).1 = !b ∧ ∀ j, j ≠ i → (f j).1 = b := by
  rw [exceptional, mem_filter, and_iff_right (mem_univ _)]

theorem exceptional_disjoint (m : ℕ) : Disjoint (exceptional m false) (exceptional m true) := by
  rw [disjoint_left]
  intro f hf ht
  obtain ⟨-,i,-,hi⟩ := mem_exceptional.mp hf
  obtain ⟨hh,-⟩ := mem_exceptional.mp ht
  have hs : parity true ⊆ {f i} := by
    apply image_subset_iff.mpr
    intro k _
    obtain ⟨j,-,hj⟩ := mem_image.mp (hh k)
    have he : j = i := by
      by_contra h
      have hz := hi j h
      rw [hj] at hz
      contradiction
    subst j
    exact mem_singleton.mpr hj.symm
  have hc := card_le_card hs
  rw [parity_card, card_singleton] at hc
  omega

def packException (b : Bool) (i : Fin (m+1)) (k : Index)
    (g : Fin m → Ray) : Fin (m+1) → Ray :=
  i.insertNth (α := fun _ => Ray) (!b,k) g

@[simp] theorem pack_same (b : Bool) (i : Fin (m+1)) (k : Index) (g : Fin m → Ray) :
    packException b i k g i = (!b,k) := Fin.insertNth_apply_same ..

@[simp] theorem pack_other (b : Bool) (i : Fin (m+1)) (k : Index) (g : Fin m → Ray)
    (j : Fin m) : packException b i k g (i.succAbove j) = g j :=
  Fin.insertNth_apply_succAbove ..

theorem pack_other_parity {b : Bool} {g : Fin m → Ray}
    (hg : g ∈ coverings m (parity b) (parity b)) (i : Fin (m+1)) (k : Index)
    {j : Fin (m+1)} (h : j ≠ i) : (packException b i k g j).1 = b := by
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq h
  rw [pack_other]
  exact mem_parity.mp ((mem_coverings.mp hg).1 (mem_image_of_mem _ (mem_univ _)))

theorem packed_exceptional {b : Bool} {g : Fin m → Ray}
    (hg : g ∈ coverings m (parity b) (parity b)) (i : Fin (m+1)) (k : Index) :
    packException b i k g ∈ exceptional (m+1) b := by
  refine mem_exceptional.mpr ⟨?_,i, by rw [pack_same], fun _ => pack_other_parity hg i k⟩
  intro l
  obtain ⟨j,-,hj⟩ := mem_image.mp ((mem_coverings.mp hg).2
    (show (b,l) ∈ parity b from mem_parity.mpr rfl))
  exact mem_image.mpr ⟨i.succAbove j, mem_univ _, by rw [pack_other,hj]⟩

theorem pack_unique {b : Bool} {g g' : Fin m → Ray}
    (hg : g ∈ coverings m (parity b) (parity b)) {i i' : Fin (m+1)} {k k' : Index}
    (he : packException b i k g = packException b i' k' g') :
    (i,k,g) = (i',k',g') := by
  have hi : i' = i := by
    by_contra h
    have hh := pack_other_parity hg i k h
    rw [he, pack_same] at hh
    cases b <;> contradiction
  subst i'
  have hk := congrFun he i
  rw [pack_same, pack_same] at hk
  have hkk : k = k' := congrArg Prod.snd hk
  have hgg : g = g' := funext fun j => by
    simpa only [pack_other] using congrFun he (i.succAbove j)
  rw [hkk,hgg]

theorem exists_pack {b : Bool} {f : Fin (m+1) → Ray}
    (hf : f ∈ exceptional (m+1) b) :
    ∃ i k g, g ∈ coverings m (parity b) (parity b) ∧ packException b i k g = f := by
  obtain ⟨hc,i,hi,hr⟩ := mem_exceptional.mp hf
  let g : Fin m → Ray := fun j => f (i.succAbove j)
  refine ⟨i,(f i).2,g,mem_coverings.mpr ⟨?_,?_⟩,?_⟩
  · apply image_subset_iff.mpr
    exact fun j _ => mem_parity.mpr (hr _ (i.succAbove_ne j))
  · apply image_subset_iff.mpr
    intro k _
    obtain ⟨j,-,hj⟩ := mem_image.mp (hc k)
    have hji : j ≠ i := by
      intro h
      subst j
      rw [hj] at hi
      cases b <;> contradiction
    obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hji
    exact mem_image.mpr ⟨t,mem_univ _,hj⟩
  · funext j
    by_cases h : j = i
    · subst j
      rw [pack_same]
      exact Prod.ext hi.symm rfl
    obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq h
    exact pack_other ..

theorem exceptional_card (m : ℕ) (b : Bool) :
    (exceptional (m+1) b).card = (m+1) * (4 * hits m 4 4) := by
  let codes := (univ : Finset (Fin (m+1))) ×ˢ
    (univ : Finset Index) ×ˢ coverings m (parity b) (parity b)
  have hc : codes.card = (exceptional (m+1) b).card := by
    apply card_bij (fun z _ => packException b z.1 z.2.1 z.2.2)
    · rintro ⟨i,k,g⟩ h
      exact packed_exceptional (mem_product.mp (mem_product.mp h).2).2 i k
    · rintro ⟨i,k,g⟩ h ⟨i',k',g'⟩ _ he
      exact pack_unique (mem_product.mp (mem_product.mp h).2).2 he
    · intro f hf
      obtain ⟨i,k,g,hg,rfl⟩ := exists_pack hf
      exact ⟨(i,k,g),mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,hg⟩⟩,rfl⟩
  rw [← hc]
  unfold codes
  rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
    coverings_card _ Subset.rfl, parity_card]

end FourCube

end FiniteMath.Boundary.Expansion.Sixth
end
