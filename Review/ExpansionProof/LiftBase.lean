module

public import Review.ExpansionProof.CoreHalf
public import Review.ExpansionProof.PlaceSupport

@[expose] public section

/-! # Removing signed copies of coordinate functions

For a fixed signed partition, forgetting all but the representatives is
inverse to duplicating the coordinates, on subspaces obeying that partition.
The sign sections correspond bijectively. In particular this step preserves
dimension and sign count separately, before inactive labels are removed.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Function Core
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k) (U : Space k) (V : Space m)

/-- Projection onto the representative of each block. -/
def repMap : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) := LinearMap.funLeft ℝ ℝ C.rep

@[simp] theorem repMap_apply (x : Fin m → ℝ) (i : Fin k) : repMap C x i = x (C.rep i) := rfl

@[simp] theorem repMap_lift (x : Fin k → ℝ) : repMap C (C.lift x) = x :=
  funext fun i => C.lift_rep x i

theorem lift_repMap {x : Fin m → ℝ} (hx : x ∈ C.space) : C.lift (repMap C x) = x := by
  obtain ⟨z, rfl⟩ := hx
  rw [repMap_lift]

def liftSpace : Space m := U.map C.lift

def forget : Space k := V.map (repMap C)

theorem liftSpace_le : liftSpace C U ≤ C.space := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

@[simp] theorem forget_liftSpace : forget C (liftSpace C U) = U := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [repMap_lift]
  · intro hx
    exact ⟨C.lift x, ⟨x, hx, rfl⟩, repMap_lift C x⟩

theorem liftSpace_forget (h : V ≤ C.space) : liftSpace C (forget C V) = V := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [lift_repMap C (h hy)]
  · intro hx
    exact ⟨repMap C x, ⟨x, hx, rfl⟩, lift_repMap C (h hx)⟩

theorem liftSpace_injective : Injective (liftSpace C) :=
  LeftInverse.injective (forget_liftSpace C)

theorem dim_liftSpace : finrank ℝ (liftSpace C U) = finrank ℝ U :=
  (Submodule.equivMapOfInjective C.lift C.lift_injective U).finrank_eq.symm

theorem duplicate_injective : Injective C.duplicate := by
  intro x y h
  funext j
  simpa [SignedCopy.duplicate, C.orient_rep, C.block_rep] using congrFun h (C.rep j)

/-- Projection of accepted signs loses no choices, even when orientations
are negative. -/
theorem accepted_liftSpace : accepted (liftSpace C U) = (accepted U).image C.duplicate := by
  ext y
  rw [mem_accepted, mem_image]
  constructor
  · rintro ⟨z, hz, he⟩
    have h : signs (y ∘ C.rep) = z :=
      (congrArg (repMap C) he).symm.trans (repMap_lift C z)
    refine ⟨y ∘ C.rep, mem_accepted.mpr (h.symm ▸ hz), ?_⟩
    have hv : signs (C.duplicate (y ∘ C.rep)) = signs y := by rw [C.signs_duplicate, h, he]
    funext i
    exact FiniteMath.Review.ExpansionGeometry.sign_injective (congrFun hv i)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨signs x, mem_accepted.mp hx, (C.signs_duplicate x).symm⟩

theorem card_liftSpace : (accepted (liftSpace C U)).card = (accepted U).card := by
  rw [accepted_liftSpace, card_image_of_injective _ (duplicate_injective C)]

theorem span_liftSpace : signSpan (liftSpace C U) = liftSpace C (signSpan U) := by
  rw [signSpan, accepted_liftSpace, coe_image, Set.image_image]
  change _ = (signSpan U).map C.lift
  rw [signSpan, Submodule.map_span, Set.image_image]
  simp only [C.signs_duplicate]

theorem spans_liftSpace : signSpan (liftSpace C U) = liftSpace C U ↔ signSpan U = U := by
  rw [span_liftSpace, (liftSpace_injective C).eq_iff]

theorem half_liftSpace :
    2 * (accepted (liftSpace C U)).card = 2 ^ finrank ℝ (liftSpace C U) ↔
      2 * (accepted U).card = 2 ^ finrank ℝ U := by
  rw [card_liftSpace, dim_liftSpace]

theorem dim_forget (h : V ≤ C.space) : finrank ℝ (forget C V) = finrank ℝ V := by
  rw [← dim_liftSpace C, liftSpace_forget C V h]

theorem card_forget (h : V ≤ C.space) : (accepted (forget C V)).card = (accepted V).card := by
  rw [← card_liftSpace C, liftSpace_forget C V h]

theorem span_forget (h : V ≤ C.space) : signSpan (forget C V) = forget C (signSpan V) := by
  rw [← forget_liftSpace C (signSpan (forget C V)), ← span_liftSpace C, liftSpace_forget C V h]

/-- The first stage of reduction removes all nontrivial copies. Some
representatives may still be inactive at this stage. -/
def NoCopies : Prop := ∀ i j, CopyAt V i j → i = j

theorem copy_refl (i : Fin m) : CopyAt V i i :=
  ⟨true, fun x _ => (one_mul (x i)).symm⟩

variable {V} {i j l : Fin m}

theorem copy_symm (h : CopyAt V i j) : CopyAt V j i := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun x hx => by rw [hb x hx, ← mul_assoc, sign_mul_self, one_mul]⟩

theorem copy_trans (h : CopyAt V i j) (g : CopyAt V j l) : CopyAt V i l := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  have hp : ∃ c, sign c = sign a * sign b := by
    refine ⟨if a then b else !b, ?_⟩
    cases a <;> cases b <;> norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]
  obtain ⟨c, hc⟩ := hp
  exact ⟨c, fun x hx => by rw [ha x hx, hb x hx, hc, mul_assoc]⟩

theorem active_of_copy (h : CopyAt V i j) (hn : i ≠ j) : i ∈ active V := by
  obtain ⟨b, hb⟩ := h
  refine mem_active.mpr fun hi => ?_
  have := hb _ hi
  simp [hn.symm] at this

theorem copy_rep (i : Fin m) : CopyAt (liftSpace C U) i (C.rep (C.block i)) := by
  refine ⟨C.orient i, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  rw [C.lift_apply, C.lift_rep]

theorem copy_reps_iff (a b : Fin k) :
    CopyAt (liftSpace C U) (C.rep a) (C.rep b) ↔ CopyAt U a b := by
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨o, fun x hx => by simpa only [C.lift_rep] using ho _ ⟨x, hx, rfl⟩⟩
  · rintro ⟨o, ho⟩
    refine ⟨o, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [C.lift_rep, C.lift_rep, ho x hx]

theorem copy_liftSpace_iff (i j : Fin m) :
    CopyAt (liftSpace C U) i j ↔ CopyAt U (C.block i) (C.block j) := by
  rw [← copy_reps_iff C U]
  have hi := copy_rep C U i
  have hj := copy_rep C U j
  exact ⟨fun h => copy_trans (copy_symm hi) (copy_trans h hj),
    fun h => copy_trans hi (copy_trans h (copy_symm hj))⟩

theorem copy_iff_block (hu : NoCopies U) (i j : Fin m) :
    CopyAt (liftSpace C U) i j ↔ C.block i = C.block j := by
  rw [copy_liftSpace_iff]
  exact ⟨hu _ _, fun h => h ▸ copy_refl U _⟩

end FiniteMath.Boundary.Expansion.Lift
end
