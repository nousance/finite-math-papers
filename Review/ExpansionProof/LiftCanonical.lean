module

public import Review.ExpansionProof.LiftLabels
public import Review.ExpansionProof.PartitionDefs

@[expose] public section

/-! # Recovering the signed partition from a labelled space

The class of a label is the set of coordinate functions equal to it up to
sign. Choose its least label, with positive orientation on the representative.
An accepted sign determines every relative orientation uniquely.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Function Core Partition
open scoped Classical

variable {m k : ℕ} (V : Space m)

def copyClass (i : Fin m) : Finset (Fin m) := univ.filter (CopyAt V i)

theorem mem_copyClass {i j : Fin m} : j ∈ copyClass V i ↔ CopyAt V i j := by
  simp [copyClass]

theorem self_mem_copyClass (i : Fin m) : i ∈ copyClass V i :=
  (mem_copyClass V).mpr (copy_refl V i)

/-- The canonical representative of a coordinate function up to sign. -/
def classRep (i : Fin m) : Fin m :=
  (copyClass V i).min' ⟨i, self_mem_copyClass V i⟩

theorem copy_classRep (i : Fin m) : CopyAt V i (classRep V i) :=
  (mem_copyClass V).mp (min'_mem _ _)

theorem classRep_min {i j : Fin m} (h : CopyAt V i j) : classRep V i ≤ j :=
  min'_le _ _ ((mem_copyClass V).mpr h)

theorem classRep_le (i : Fin m) : classRep V i ≤ i :=
  classRep_min V (copy_refl V i)

theorem copy_iff_rep (i j : Fin m) : CopyAt V i j ↔ classRep V i = classRep V j := by
  constructor
  · intro h
    exact le_antisymm (classRep_min V (copy_trans h (copy_classRep V j)))
      (classRep_min V (copy_trans (copy_symm h) (copy_classRep V i)))
  · intro he
    have h := copy_classRep V i
    rw [he] at h
    exact copy_trans h (copy_symm (copy_classRep V j))

theorem classRep_idem (i : Fin m) : classRep V (classRep V i) = classRep V i :=
  ((copy_iff_rep V _ _).mp (copy_classRep V i)).symm

def numClasses : ℕ := (univ.image (classRep V)).card

theorem numClasses_le : numClasses V ≤ m := by
  simpa only [card_fin, numClasses] using
    (card_image_le (s := univ) (f := classRep V))

theorem classRep_mem (hk : numClasses V = k) : classRep V ∈ partitions m k :=
  mem_partitions.mpr ⟨classRep_le V, classRep_idem V, hk⟩

/-- A zero coordinate, if present, is oriented positively by convention. -/
def classSign (i : Fin m) : Bool :=
  if ∀ x ∈ V, x i = x (classRep V i) then true else false

theorem classSign_mem : classSign V ∈ orientations (classRep V) := by
  apply mem_orientations.mpr
  intro i
  simp [classSign, classRep_idem]

theorem classSign_spec (i : Fin m) (x : Fin m → ℝ) (hx : x ∈ V) :
    x i = sign (classSign V i) * x (classRep V i) := by
  unfold classSign
  split
  · rename_i h
    rw [h x hx, show sign true = 1 from rfl, one_mul]
  · rename_i h
    obtain ⟨b, hb⟩ := copy_classRep V i
    cases b with
    | false => exact hb x hx
    | true =>
      exact (h fun y hy => by rw [hb y hy, show sign true = 1 from rfl, one_mul]).elim

theorem unique_sign (hne : (accepted V).Nonempty) {i j : Fin m} {a b : Bool}
    (ha : ∀ x ∈ V, x i = sign a * x j) (hb : ∀ x ∈ V, x i = sign b * x j) : a = b := by
  obtain ⟨y, hy⟩ := hne
  have hv := mem_accepted.mp hy
  exact FiniteMath.Review.ExpansionGeometry.sign_injective
    (mul_right_cancel₀ (sign_ne_zero (y j)) ((ha _ hv).symm.trans (hb _ hv)))

/-- A labelled partition and a relative orientation per nonrepresentative. -/
abbrev Signing (m k : ℕ) :=
  {p : (Fin m → Fin m) × (Fin m → Bool) //
    p.1 ∈ partitions m k ∧ p.2 ∈ orientations p.1}

def system (q : Signing m k) : SignedCopy m k := copies q.property.1 q.property.2

def signing (hk : numClasses V = k) : Signing m k :=
  ⟨(classRep V, classSign V), classRep_mem V hk, classSign_mem V⟩

theorem le_system (hk : numClasses V = k) : V ≤ (system (signing V hk)).space := by
  intro x hx
  exact (mem_space (classRep_mem V hk) (classSign_mem V)).mpr fun i => classSign_spec V i x hx

theorem noCopies_forget (hk : numClasses V = k) :
    NoCopies (forget (system (signing V hk)) V) := by
  let C := system (signing V hk)
  have he (j : Fin k) : classRep V (C.rep j) = C.rep j := by
    rw [← rep_block (classRep_mem V hk) (classSign_mem V) (C.rep j)]
    exact congrArg C.rep (C.block_rep j)
  rintro a b ⟨o, ho⟩
  have hcopy : CopyAt V (C.rep a) (C.rep b) :=
    ⟨o, fun x hx => ho (repMap C x) ⟨x, hx, rfl⟩⟩
  have hr := (copy_iff_rep V _ _).mp hcopy
  rw [he, he] at hr
  exact rep_injective C hr

theorem dim_le_numClasses : finrank ℝ V ≤ numClasses V := by
  have h := Submodule.finrank_mono (le_system V rfl)
  rwa [SignedCopy.dim] at h

variable (q : Signing m k) (U : Space k)

theorem classRep_lift (hu : NoCopies U) :
    classRep (liftSpace (system q) U) = q.val.1 := by
  let C := system q
  let T := liftSpace C U
  have he (j : Fin m) : C.rep (C.block j) = q.val.1 j :=
    rep_block q.property.1 q.property.2 j
  funext i
  change classRep T i = q.val.1 i
  apply le_antisymm
  · rw [← he]
    exact classRep_min T (copy_rep C U i)
  · have h := (copy_iff_block C U hu _ _).mp (copy_classRep T i)
    rw [← he, h, he]
    exact (mem_partitions.mp q.property.1).1 _

theorem numClasses_lift (hu : NoCopies U) : numClasses (liftSpace (system q) U) = k := by
  rw [numClasses, classRep_lift q U hu]
  exact (mem_partitions.mp q.property.1).2.2

theorem classSign_lift (hu : NoCopies U) (hne : (accepted U).Nonempty) :
    classSign (liftSpace (system q) U) = q.val.2 := by
  let C := system q
  have hv : (accepted (liftSpace C U)).Nonempty := by
    rw [← card_pos, card_liftSpace, card_pos]
    exact hne
  funext i
  refine unique_sign _ hv (classSign_spec _ i) ?_
  intro x hx
  rw [classRep_lift q U hu]
  exact (mem_space q.property.1 q.property.2).mp (liftSpace_le C U hx) i

theorem signing_lift (hu : NoCopies U) (hne : (accepted U).Nonempty)
    (hk : numClasses (liftSpace (system q) U) = k) :
    signing (liftSpace (system q) U) hk = q :=
  Subtype.ext (Prod.ext (classRep_lift q U hu) (classSign_lift q U hu hne))

end FiniteMath.Boundary.Expansion.Lift
end
