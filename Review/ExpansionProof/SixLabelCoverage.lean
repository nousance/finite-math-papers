module

public import Review.ExpansionProof.SixLabelTests

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# Counting labelled projective columns

Use inclusion-exclusion on the required columns. Functions into the
allowed set can repeat values. Thus the same count covers arrays with
and without signed copies, and the answer works for any number of labels.
-/

/-- Assign one projective column to every label, using only `s` and
covering every element of `t`. -/
def coverings (m : ℕ) (s t : Finset Ray) : Finset (Fin m → Ray) :=
  univ.filter (fun f => univ.image f ⊆ s ∧ t ⊆ univ.image f)

@[simp] theorem mem_coverings {s t : Finset Ray} {f : Fin m → Ray} :
    f ∈ coverings m s t ↔ univ.image f ⊆ s ∧ t ⊆ univ.image f := by
  simp [coverings]

theorem empty_cover (m : ℕ) (s : Finset Ray) :
    (coverings m s ∅).card = s.card ^ m := by
  let f : (Fin m → ↥s) → Fin m → Ray := fun g j => (g j).val
  have hi : Injective f := fun _ _ h => funext fun j => Subtype.ext (congrFun h j)
  have he : coverings m s ∅ = univ.image f := by
    ext g
    rw [mem_coverings, image_subset_iff, mem_image]
    constructor
    · rintro ⟨hs,-⟩
      exact ⟨fun j => ⟨g j, hs j (mem_univ _)⟩,mem_univ _,rfl⟩
    · rintro ⟨g,-,rfl⟩
      exact ⟨fun j _ => (g j).property, empty_subset _⟩
  rw [he, card_image_of_injective _ hi, card_univ, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin]

theorem coverings_mono {s s' t : Finset Ray} (h : s ⊆ s') :
    coverings m s t ⊆ coverings m s' t := by
  intro f hf
  obtain ⟨hs,ht⟩ := mem_coverings.mp hf
  exact mem_coverings.mpr ⟨hs.trans h,ht⟩

theorem cover_insert (m : ℕ) (s t : Finset Ray) (p : Ray) :
    coverings m s (insert p t) = coverings m s t \ coverings m (s.erase p) t := by
  ext f
  rw [mem_sdiff, mem_coverings, mem_coverings, mem_coverings, subset_erase,
    insert_subset_iff]
  tauto

/-- Count maps out of an m-set into an n-set which hit k specified points. -/
def hits (m : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n ^ m
  | k+1, n => hits m k n - hits m k (n-1)

theorem coverings_card (m : ℕ) {s t : Finset Ray} (h : t ⊆ s) :
    (coverings m s t).card = hits m t.card s.card := by
  induction t using Finset.induction_on generalizing s with
  | empty => rw [card_empty, empty_cover, hits]
  | @insert p t hp ih =>
    obtain ⟨hs,ht⟩ := insert_subset_iff.mp h
    rw [cover_insert, card_sdiff_of_subset (coverings_mono (erase_subset _ _)),
      ih ht, ih (subset_erase.mpr ⟨ht,hp⟩), card_insert_of_notMem hp,
      card_erase_of_mem hs, hits]

def parity (b : Bool) : Finset Ray := univ.image (fun i => (b,i))

@[simp] theorem mem_parity {b : Bool} {p : Ray} : p ∈ parity b ↔ p.1 = b := by
  rcases p with ⟨a,i⟩
  simp [parity, eq_comm]

theorem parity_card (b : Bool) : (parity b).card = 4 := by
  rw [parity, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp [Index]

theorem ray_card : (univ : Finset Ray).card = 8 := by simp [Ray, Index]

def oneSide (m : ℕ) (b : Bool) : Finset (Fin m → Ray) :=
  coverings m univ (parity b) \ coverings m (parity b) (parity b)

theorem oneSide_card (m : ℕ) (b : Bool) :
    (oneSide m b).card = hits m 4 8 - hits m 4 4 := by
  rw [oneSide, card_sdiff_of_subset (coverings_mono (subset_univ _)),
    coverings_card _ (subset_univ _), coverings_card _ (Subset.rfl),
    parity_card, ray_card]

theorem mem_oneSide {f : Fin m → Ray} {b : Bool} :
    f ∈ oneSide m b ↔
      (∀ i, (b,i) ∈ univ.image f) ∧ ∃ j, (!b,j) ∈ univ.image f := by
  rw [oneSide, mem_sdiff, mem_coverings, mem_coverings]
  constructor
  · rintro ⟨⟨-,ht⟩,hn⟩
    refine ⟨fun i => ht (mem_parity.mpr rfl), ?_⟩
    by_contra! h
    apply hn
    refine ⟨?_,ht⟩
    rintro ⟨a,i⟩ ha
    rw [mem_parity]
    change a = b
    by_contra hne
    have he : a = !b := by cases a <;> cases b <;> simp_all
    exact h i (he ▸ ha)
  · rintro ⟨h,j,hj⟩
    refine ⟨⟨subset_univ _,?_⟩, fun hn => ?_⟩
    · rintro ⟨a,i⟩ ha
      have : a = b := mem_parity.mp ha
      exact this.symm ▸ h i
    · have : (!b) = b := mem_parity.mp (hn.1 hj)
      cases b <;> contradiction

theorem both_sides (m : ℕ) :
    oneSide m false ∩ oneSide m true = coverings m univ univ := by
  ext f
  rw [mem_inter, mem_oneSide, mem_oneSide, mem_coverings]
  constructor
  · rintro ⟨⟨hf,-⟩,⟨ht,-⟩⟩
    refine ⟨subset_univ _,?_⟩
    rintro ⟨_|_,i⟩ _
    · exact hf i
    · exact ht i
  · rintro ⟨-,ha⟩
    exact ⟨⟨fun i => ha (mem_univ _),0,ha (mem_univ _)⟩,
      ⟨fun i => ha (mem_univ _),0,ha (mem_univ _)⟩⟩

theorem mem_sides {f : Fin m → Ray} :
    f ∈ oneSide m false ∪ oneSide m true ↔ Good (univ.image f) := by
  rw [mem_union, mem_oneSide, mem_oneSide]
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨_|_,h⟩
    · exact Or.inl h
    · exact Or.inr h

theorem sides_card (m : ℕ) :
    (oneSide m false ∪ oneSide m true).card =
      2 * (hits m 4 8 - hits m 4 4) - hits m 8 8 := by
  rw [card_union, both_sides, oneSide_card, oneSide_card,
    coverings_card _ Subset.rfl, ray_card, two_mul]

end FourCube

end FiniteMath.Boundary.Expansion.Sixth
end
