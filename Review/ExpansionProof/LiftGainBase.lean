module

public import Review.ExpansionProof.LiftGainPlace
public import Review.ExpansionProof.Lift

@[expose] public section

/-!
# One-zero words in signed lifts

A nontrivial copy block cannot contain a lone zero. At an uncopied
representative the sign-word bijection commutes with forcing that
coordinate to zero, including both choices of the ignored bit.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Core Finset Function
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k) (U : Space k)

theorem forcedZero_of_copy {V : Space m} {i j : Fin m} (h : CopyAt V i j)
    (hne : i ≠ j) : forcedZero V i = ∅ := by
  obtain ⟨b,hb⟩ := h
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  have h := hb _ (mem_forcedZero.mp hy)
  rw [update_self,update_of_ne hne.symm] at h
  exact mul_ne_zero (sign_ne_zero b) (sign_ne_zero (y j)) h.symm

theorem forcedZero_deleted {i : Fin m} (hi : i ∈ deleted C) :
    forcedZero (liftSpace C U) i = ∅ :=
  forcedZero_of_copy (copy_rep C U i) ((mem_deleted C).mp hi).symm

theorem forcedZero_copied {j : Fin k} (hj : j ∈ copied C) :
    forcedZero (liftSpace C U) (C.rep j) = ∅ := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact forcedZero_of_copy (copy_symm (copy_rep C U i)) ((mem_deleted C).mp hi)

theorem uncopied_iff {j : Fin k} (hj : j ∉ copied C) (i : Fin m) :
    C.block i = j ↔ i = C.rep j := by
  constructor
  · intro h
    by_contra hn
    exact hj (mem_image.mpr ⟨i,(mem_deleted C).mpr (by rw [h]; exact Ne.symm hn),h⟩)
  · rintro rfl
    exact C.block_rep _

theorem update_duplicate {j : Fin k} (hj : j ∉ copied C) (x : Fin k → Bool) :
    update (signs (C.duplicate x)) (C.rep j) 0 = C.lift (update (signs x) j 0) := by
  rw [C.signs_duplicate]
  funext i
  by_cases hi : i = C.rep j
  · subst i
    rw [update_self,C.lift_rep,update_self]
  · rw [update_of_ne hi,C.lift_apply,C.lift_apply,
      update_of_ne (mt (uncopied_iff C hj i).mp hi)]

theorem forcedZero_uncopied {j : Fin k} (hj : j ∉ copied C) :
    forcedZero (liftSpace C U) (C.rep j) = (forcedZero U j).image C.duplicate := by
  ext y
  rw [mem_forcedZero,mem_image]
  constructor
  · rintro ⟨z,hz,he⟩
    let x := y ∘ C.rep
    have hx : update (signs x) j 0 = z := by
      rw [← repMap_lift C z,he]
      funext l
      by_cases hl : l = j
      · subst l
        simp
      · rw [repMap_apply,update_of_ne hl,update_of_ne ((rep_injective C).ne hl)]
        rfl
    refine ⟨x,mem_forcedZero.mpr (hx.symm ▸ hz),?_⟩
    have h : update (signs (C.duplicate x)) (C.rep j) 0 = update (signs y) (C.rep j) 0 := by
      rw [update_duplicate C hj,hx,he]
    funext i
    by_cases hi : i = C.rep j
    · subst i
      simp [SignedCopy.duplicate,C.orient_rep,C.block_rep,x]
    · have hi' := congrFun h i
      rw [update_of_ne hi,update_of_ne hi] at hi'
      exact FiniteMath.Review.ExpansionGeometry.sign_injective hi'
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,mem_forcedZero.mp hx,(update_duplicate C hj x).symm⟩

theorem forcedZero_card_lift {j : Fin k} (hj : j ∉ copied C) :
    (forcedZero (liftSpace C U) (C.rep j)).card = (forcedZero U j).card := by
  rw [forcedZero_uncopied C U hj,card_image_of_injective _ (duplicate_injective C)]

theorem gain_liftSpace : gain (liftSpace C U) =
    ∑ j ∈ active U \ copied C, ((forcedZero U j).card : ℝ) / (accepted U).card := by
  have hs : (active U \ copied C).image C.rep ⊆ active (liftSpace C U) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (active_rep C U j).mpr (mem_union_left _ (mem_sdiff.mp hj).1)
  have hz (i : Fin m) (hi : i ∈ active (liftSpace C U))
      (hn : i ∉ (active U \ copied C).image C.rep) : forcedZero (liftSpace C U) i = ∅ := by
    rw [active_liftSpace] at hi
    rcases mem_union.mp hi with hd|hr
    · exact forcedZero_deleted C U hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    apply forcedZero_copied
    by_contra h
    exact hn (mem_image_of_mem _ (mem_sdiff.mpr ⟨(mem_union.mp hj).resolve_right h,h⟩))
  rw [gain_eq_card,card_liftSpace,← sum_subset hs (fun i hi hn => by simp [hz i hi hn]),
    sum_image (rep_injective C).injOn]
  exact sum_congr rfl fun j hj => by rw [forcedZero_card_lift C U (mem_sdiff.mp hj).2]

theorem gain_lift_of_disjoint (h : Disjoint (active U) (copied C)) :
    gain (liftSpace C U) = gain U := by
  rw [gain_liftSpace,sdiff_eq_self_of_disjoint h,gain_eq_card]

theorem gain_lift_of_empty (h : ∀ i ∈ active U, forcedZero U i = ∅) :
    gain (liftSpace C U) = 0 := by
  rw [gain_liftSpace]
  apply sum_eq_zero
  intro i hi
  simp [h i (mem_sdiff.mp hi).1]

theorem gain_copy : gain C.space = 0 := by
  have he : liftSpace C ⊤ = C.space := by rw [liftSpace,Submodule.map_top]; rfl
  rw [← he,gain_liftSpace]
  simp [active]

end FiniteMath.Boundary.Expansion.Lift
end
