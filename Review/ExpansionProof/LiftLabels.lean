module

public import Review.ExpansionProof.LiftBase

@[expose] public section

/-! # Accounting for active coordinates under signed lifts

A deleted member of a copy block is always active in the lift. Its
representative becomes active too unless it was already active. This
gives the exact support and the criterion for attaining two new active
coordinates per copy.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Function Core Place
open scoped Classical

variable {m k s : ℕ} (C : SignedCopy m k) (U : Space k)

theorem rep_injective : Injective C.rep :=
  LeftInverse.injective C.block_rep

include C in
theorem num_blocks_le : k ≤ m := by
  simpa using Fintype.card_le_of_injective C.rep (rep_injective C)

/-- The original labels other than the chosen representatives. -/
def deleted : Finset (Fin m) := (univ.image C.rep)ᶜ

/-- The indices of blocks of size at least two. -/
def copied : Finset (Fin k) := (deleted C).image C.block

theorem card_deleted : (deleted C).card = m - k := by
  rw [deleted, card_compl, card_image_of_injective _ (rep_injective C), card_fin, Fintype.card_fin]

theorem mem_deleted {i : Fin m} : i ∈ deleted C ↔ C.rep (C.block i) ≠ i := by
  rw [deleted, mem_compl]
  constructor
  · exact fun h he => h (mem_image.mpr ⟨_, mem_univ _, he⟩)
  · rintro h hi
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi
    exact h (by rw [C.block_rep])

theorem deleted_active : deleted C ⊆ active (liftSpace C U) :=
  fun i hi => active_of_copy (copy_rep C U i) ((mem_deleted C).mp hi).symm

theorem active_rep (j : Fin k) :
    C.rep j ∈ active (liftSpace C U) ↔ j ∈ active U ∪ copied C := by
  constructor
  · intro ha
    by_contra hn
    rw [mem_union, not_or] at hn
    have hu : Pi.single j (1 : ℝ) ∈ U := by simpa using hn.1
    apply mem_active.mp ha
    refine ⟨_, hu, ?_⟩
    funext i
    by_cases hij : C.block i = j
    · have he : i = C.rep j := by
        by_contra h
        exact hn.2 (mem_image.mpr ⟨i,
          (mem_deleted C).mpr (by rw [hij]; exact Ne.symm h), hij⟩)
      rw [he, C.lift_rep, Pi.single_eq_same, Pi.single_eq_same]
    · have h : i ≠ C.rep j := fun he => hij (by rw [he, C.block_rep])
      rw [C.lift_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne h, mul_zero]
  · intro h
    rcases mem_union.mp h with hu | hc
    · apply mem_active.mpr
      intro hv
      have he : repMap C (Pi.single (C.rep j) 1) = Pi.single j 1 := by
        ext i
        simp [Pi.single_apply, (rep_injective C).eq_iff]
      have hm : repMap C (Pi.single (C.rep j) 1) ∈ forget C (liftSpace C U) :=
        ⟨_, hv, rfl⟩
      rw [forget_liftSpace, he] at hm
      exact mem_active.mp hu hm
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      exact active_of_copy (copy_symm (copy_rep C U i)) ((mem_deleted C).mp hi)

theorem active_liftSpace :
    active (liftSpace C U) = deleted C ∪ (active U ∪ copied C).image C.rep := by
  ext i
  rw [mem_union]
  constructor
  · intro ha
    by_cases hi : i ∈ deleted C
    · exact Or.inl hi
    rw [mem_deleted, not_ne_iff] at hi
    exact Or.inr (mem_image.mpr ⟨_, (active_rep C U _).mp (by rw [hi]; exact ha), hi⟩)
  · rintro (hi | hi)
    · exact deleted_active C U hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact (active_rep C U j).mpr hj

theorem card_active_liftSpace :
    (active (liftSpace C U)).card = m - k + (active U ∪ copied C).card := by
  have hd : Disjoint (deleted C) ((active U ∪ copied C).image C.rep) := by
    rw [disjoint_left]
    intro i hi hj
    exact mem_compl.mp hi (image_mono C.rep (subset_univ _) hj)
  rw [active_liftSpace, card_union_of_disjoint hd, card_deleted,
    card_image_of_injective _ (rep_injective C)]

theorem card_active_le :
    (active (liftSpace C U)).card ≤ (active U).card + 2 * (m - k) := by
  have hc : (copied C).card ≤ (deleted C).card := card_image_le
  rw [card_deleted] at hc
  rw [card_active_liftSpace]
  have := card_union_le (active U) (copied C)
  omega

/-- All copies must be disjoint pairs attached to inactive representatives
for the support bound to be attained. -/
theorem card_active_eq_iff :
    (active (liftSpace C U)).card = (active U).card + 2 * (m - k) ↔
      Disjoint (active U) (copied C) ∧ Set.InjOn C.block ↑(deleted C) := by
  have hc : (copied C).card ≤ (deleted C).card := card_image_le
  have he : (copied C).card = (deleted C).card ↔ Set.InjOn C.block ↑(deleted C) :=
    card_image_iff
  rw [card_deleted] at hc he
  rw [card_active_liftSpace, ← he, ← card_union_eq_card_add_card]
  have := card_union_le (active U) (copied C)
  omega

variable {I : Finset (Fin k)} (h : I.card = s) (T : Space s)

theorem active_inflate_subset : active (inflate h T) ⊆ I := by
  intro i hi
  obtain ⟨j, rfl⟩ := (labels h).surjective i
  cases j with
  | inl j => exact labels_inl h j
  | inr j =>
    rw [inflate, active_inr] at hi
    simp at hi

theorem copy_inflate_iff (i j : Fin s) :
    CopyAt (inflate h T) (labels h (.inl i)) (labels h (.inl j)) ↔ CopyAt T i j := by
  constructor
  · rintro ⟨o, ho⟩
    refine ⟨o, fun x hx => ?_⟩
    let y := (coords (labels h)).symm (x, 0)
    have hy : projLeft (labels h) y = x := projLeft_coords_symm _ _
    have hv := ho y ((mem_inflate h T).mpr (by rwa [hy]))
    change projLeft (labels h) y i = sign o * projLeft (labels h) y j at hv
    rwa [hy] at hv
  · rintro ⟨o, ho⟩
    exact ⟨o, fun x hx => ho _ ((mem_inflate h T).mp hx)⟩

theorem noCopies_inflate : NoCopies (inflate h T) ↔ NoCopies T := by
  constructor
  · intro hn i j hij
    exact Sum.inl.inj ((labels h).injective (hn _ _ ((copy_inflate_iff h T i j).mpr hij)))
  · intro hn i j hij
    by_contra hne
    have hi := active_inflate_subset h T (active_of_copy hij hne)
    have hj := active_inflate_subset h T (active_of_copy (copy_symm hij) (Ne.symm hne))
    obtain ⟨a, rfl⟩ := (mem_iff_inl h).mp hi
    obtain ⟨b, rfl⟩ := (mem_iff_inl h).mp hj
    exact hne (by rw [hn _ _ ((copy_inflate_iff h T a b).mp hij)])

theorem noCopies_shrink (ha : active U ⊆ I) : NoCopies (shrink h U) ↔ NoCopies U := by
  rw [← noCopies_inflate h, inflate_shrink h U ha]

theorem reduced_iff : Reduced T ↔ active T = univ ∧ NoCopies T := by
  exact and_congr_left' ⟨eq_univ_of_forall, fun he i => by rw [he]; exact mem_univ _⟩

theorem reduced_shrink (ha : active U = I) (hn : NoCopies U) : Reduced (shrink h U) :=
  (reduced_iff _).mpr ⟨active_shrink h U ha, (noCopies_shrink U h ha.le).mpr hn⟩

end FiniteMath.Boundary.Expansion.Lift
end
