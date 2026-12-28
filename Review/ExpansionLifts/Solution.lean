module

public import Review.ExpansionProof.LiftEquiv

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Module Finset
open scoped Classical

namespace SignedLifts

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m d k s : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

/-- Each space spanned by signs occurs once. Retain those of codimension d
with exactly half the maximal sign count in their dimension. -/
def sections (m d : ℕ) : Finset (Space m) :=
  let words := (univ : Finset (Fin m → Bool))
  let spaces := words.powerset.image fun S : Finset (Fin m → Bool) =>
    Submodule.span ℝ (signs '' (S : Set (Fin m → Bool)))
  spaces.filter fun V => finrank ℝ V + d = m ∧
    2 * (words.filter fun y => signs y ∈ V).card = 2 ^ finrank ℝ V

def SameBlock (V : Space m) (i j : Fin m) : Prop :=
  (∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j)

/-- All labels are active and no two coordinate functions are signed copies. -/
def cores (s r : ℕ) : Finset (Space s) :=
  (sections s r).filter fun V =>
    (∀ i, Pi.single i (1 : ℝ) ∉ V) ∧ ∀ i j, SameBlock V i j → i = j

/-- A partition into k blocks with one relative sign per label.
P sends a label to the least member of its block. Representatives
have positive orientation. -/
abbrev Signing (m k : ℕ) :=
  {q : (Fin m → Fin m) × (Fin m → Bool) //
    let P := q.1
    (∀ i, P i ≤ i) ∧ (∀ i, P (P i) = P i) ∧
      (univ.image P).card = k ∧ ∀ i, q.2 (P i) = true}

/-- Number representatives in increasing order. -/
def representative (q : Signing m k) (j : Fin k) : Fin m :=
  ((univ.image q.val.1).orderIsoOfFin q.property.2.2.1 j).val

abbrev ActiveSet (k s : ℕ) := ↥(powersetCard s (univ : Finset (Fin k)))

/-- Fix a numbering of each selected subset, so it contributes only once. -/
def selected (A : ActiveSet k s) (j : Fin s) : Fin k :=
  ((equivFinOfCardEq (mem_powersetCard.mp A.property).2).symm j).val

/-- A core of defect r and size s on s of the k representatives. -/
abbrev PlacedCore (k r : ℕ) :=
  Σ s : Fin (k + 1), ActiveSet k s.val × ↥(cores s.val r)

/-- After deleting d−r copies, m−d+r representatives remain. -/
abbrev Records (m d : ℕ) :=
  Σ r : Fin (d + 1), Signing m (m - d + r.val) × PlacedCore (m - d + r.val) r.val

/-- Impose the signed copies and the core equations. Representatives
outside the selected subset have no further constraints. -/
def Allows (p : Records m d) (x : Fin m → ℝ) : Prop :=
  let ⟨_, q, _, A, T⟩ := p
  (∀ i, x i = signs q.val.2 i * x (q.val.1 i)) ∧
    (fun j => x (representative q (selected A j))) ∈ T.val

def blockRep (p : Records m d) : Fin m → Fin m := p.2.1.val.1

end SignedLifts

open SignedLifts

namespace SignedLifts

open Expansion

variable {m d k s r : ℕ}

private theorem sign_pool (m : ℕ) :
    (univ : Finset (Fin m → Bool)).powerset.image (fun S : Finset (Fin m → Bool) =>
      Submodule.span ℝ (signs '' (S : Set (Fin m → Bool)))) = Correction.pool false m := by
  ext V
  rw [mem_image, Correction.mem_sign_pool]
  constructor
  · rintro ⟨S, _, hS⟩
    apply le_antisymm (Core.signSpan_le V)
    refine hS.ge.trans (Submodule.span_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Core.mem_accepted.mpr (hS.le (Submodule.subset_span ⟨x, hx, rfl⟩)), rfl⟩
  · exact fun h => ⟨Core.accepted V, mem_powerset.mpr (subset_univ _), h⟩

private theorem sections_iff (d : ℕ) (V : Space m) :
    V ∈ sections m d ↔ V ∈ Correction.spanned m d := by
  simp only [sections, sign_pool, mem_filter, Correction.mem_sign_pool, Correction.mem_spanned_half]
  rfl

private theorem sameBlock_iff (V : Space m) (i j : Fin m) :
    SameBlock V i j ↔ Core.CopyAt V i j := by
  constructor
  · rintro (h | h)
    · exact ⟨true, fun x hx => by rw [h x hx, show Core.sign true = 1 from rfl, one_mul]⟩
    · exact ⟨false, fun x hx => by rw [h x hx, show Core.sign false = -1 from rfl, neg_one_mul]⟩
  · rintro ⟨b, hb⟩
    cases b with
    | false =>
      right
      intro x hx
      rw [hb x hx, show Core.sign false = -1 from rfl, neg_one_mul]
    | true =>
      left
      intro x hx
      rw [hb x hx, show Core.sign true = 1 from rfl, one_mul]

private theorem cores_iff (r : ℕ) (T : Space s) : T ∈ cores s r ↔ T ∈ Lift.cores s r := by
  simp only [cores, sections_iff, Lift.cores, mem_filter, sameBlock_iff,
    Core.Reduced, mem_active]

private def signingEquiv (m k : ℕ) : Signing m k ≃ Lift.Signing m k :=
  Equiv.subtypeEquivRight fun _ => by
    simp only [Partition.mem_partitions, Partition.mem_orientations, and_assoc]

private def recordsEquiv (m d : ℕ) : Records m d ≃ Lift.LiftData m d :=
  Equiv.sigmaCongrRight fun r =>
    Equiv.prodCongr (signingEquiv _ _) (Equiv.sigmaCongrRight fun _ =>
      Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeEquivRight (cores_iff r.val)))

private def assemble (h : d ≤ m) : Records m d ≃ ↥(sections m d) :=
  ((recordsEquiv m d).trans (Lift.liftEquiv h).symm).trans
    (Equiv.subtypeEquivRight fun V => (sections_iff d V).symm)

private theorem mem_lift (C : Core.SignedCopy m k) (U : Space k) (x : Fin m → ℝ) :
    x ∈ Lift.liftSpace C U ↔ x ∈ C.space ∧ Lift.repMap C x ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, by rwa [Lift.repMap_lift]⟩
  · exact fun ⟨hx, hu⟩ => ⟨_, hu, Lift.lift_repMap C hx⟩

private theorem assemble_allows (h : d ≤ m) (p : Records m d) (x : Fin m → ℝ) :
    x ∈ (assemble h p).val ↔ Allows p x := by
  obtain ⟨r, q, s, A, T⟩ := p
  let z := signingEquiv _ _ q
  change x ∈ Lift.realize z A T.val ↔ _
  rw [Lift.realize, mem_lift, Lift.system, Partition.mem_space, Place.mem_inflate]
  rfl

private theorem assemble_blocks (h : d ≤ m) (p : Records m d) (i j : Fin m) :
    SameBlock (assemble h p).val i j ↔ blockRep p i = blockRep p j := by
  obtain ⟨r, q, s, A, T⟩ := p
  let z := signingEquiv _ _ q
  have ht := (cores_iff _ T.val).mp T.property
  have hn := (Lift.mem_distinct.mp (Lift.realize_distinct A ht)).2
  change SameBlock (Lift.realize z A T.val) i j ↔ z.val.1 i = z.val.1 j
  rw [sameBlock_iff, Lift.realize, Lift.copy_iff_block _ _ hn,
    ← (Lift.rep_injective (Lift.system z)).eq_iff, Lift.system,
    Partition.rep_block, Partition.rep_block]

private theorem no_sections (h : m < d) (V : sections m d) : False := by
  have := (Correction.mem_spanned.mp ((sections_iff d _).mp V.property)).2.1
  omega

private theorem no_records (h : m < d) (p : Records m d) : False := by
  obtain ⟨r, _, s, _, T⟩ := p
  have ht := (cores_iff _ T.val).mp T.property
  obtain ⟨_, hd, _, hc⟩ := Lift.mem_cores.mp ht
  have hs := s.isLt
  rw [show finrank ℝ T.val = 0 by omega, pow_zero] at hc
  omega

private def emptyEquiv (h : m < d) : Records m d ≃ ↥(sections m d) where
  toFun p := (no_records h p).elim
  invFun V := (no_sections h V).elim
  left_inv p := (no_records h p).elim
  right_inv V := (no_sections h V).elim

private theorem weighted (E : Records m d ≃ ↥(sections m d)) (B : Type) [AddCommMonoid B]
    (f : Space m → B) : (∑ V ∈ sections m d, f V) = ∑ p : Records m d, f (E p).val := by
  rw [← sum_attach]
  exact (E.sum_comp (fun V => f V.val)).symm

end SignedLifts

/-- Signed lifting is bijective. The original coordinate functions recover
the partition, and every weight is evaluated on the full labelled space. -/
theorem signed_lift_equivalence :
    ∀ m d : ℕ, ∃ E : Records m d ≃ ↥(sections m d),
      (∀ p x, x ∈ (E p).val ↔ Allows p x) ∧
      (∀ p i j, SameBlock (E p).val i j ↔ blockRep p i = blockRep p j) ∧
      ∀ (B : Type) [AddCommMonoid B] (f : Space m → B),
        (∑ V ∈ sections m d, f V) = ∑ p : Records m d, f (E p).val := by
  intro m d
  rcases le_or_gt d m with h | h
  · exact ⟨SignedLifts.assemble h, SignedLifts.assemble_allows h,
      SignedLifts.assemble_blocks h, SignedLifts.weighted _⟩
  · exact ⟨SignedLifts.emptyEquiv h, fun p => (SignedLifts.no_records h p).elim,
      fun p => (SignedLifts.no_records h p).elim, SignedLifts.weighted _⟩

#print axioms signed_lift_equivalence

end FiniteMath.Boundary.Verification
end
