module

public import Review.NearFair.CopySpaces

@[expose] public section

/-!
# Canonical signed copy partitions at every defect

Each row points to the least row in its proportionality class. The root
sign is fixed to false. This represents arbitrary disjoint signed blocks,
including singleton blocks, without ordering the blocks themselves.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def ValidCopyPartition {n : ℕ} (l : (Fin n → Fin n) × (Fin n → Bool)) : Prop :=
  (∀ i, l.1 (l.1 i) = l.1 i) ∧ (∀ i, l.1 i ≤ i) ∧ (∀ i, l.1 i = i → l.2 i = false)

abbrev CopyPartition (n : ℕ) := {l : (Fin n → Fin n) × (Fin n → Bool) // ValidCopyPartition l}

def copyParent {n : ℕ} (l : CopyPartition n) : Fin n → Fin n := l.val.1

def copyOrientation {n : ℕ} (l : CopyPartition n) : Fin n → Bool := l.val.2

theorem copyParent_idempotent {n : ℕ} (l : CopyPartition n) (i : Fin n) :
    copyParent l (copyParent l i) = copyParent l i := l.property.1 i

theorem copyParent_le {n : ℕ} (l : CopyPartition n) (i : Fin n) : copyParent l i ≤ i :=
  l.property.2.1 i

theorem copyOrientation_root {n : ℕ} (l : CopyPartition n) (i : Fin n)
    (hi : copyParent l i = i) : copyOrientation l i = false := l.property.2.2 i hi

theorem copyOrientation_parent {n : ℕ} (l : CopyPartition n) (i : Fin n) :
    copyOrientation l (copyParent l i) = false :=
  copyOrientation_root l _ (copyParent_idempotent l i)

def copyDependent {n : ℕ} (l : CopyPartition n) : Finset (Fin n) :=
  univ.filter (fun i => copyParent l i ≠ i)

@[simp] theorem mem_copyDependent {n : ℕ} (l : CopyPartition n) (i : Fin n) :
    i ∈ copyDependent l ↔ copyParent l i ≠ i := by simp [copyDependent]

theorem parent_not_mem_copyDependent {n : ℕ} (l : CopyPartition n) (i : Fin n) :
    copyParent l i ∉ copyDependent l := by simp [copyParent_idempotent]

def copyDefect {n : ℕ} (l : CopyPartition n) : ℕ := (copyDependent l).card

abbrev CopyLevelLabel (n k : ℕ) := {l : CopyPartition n // copyDefect l = k}

def copyPartitionPattern {n : ℕ} (l : CopyPartition n) (x : Fin n → Bool) : Prop :=
  ∀ i, x i = xor (copyOrientation l i) (x (copyParent l i))

def copyAssignment {n : ℕ} (l : CopyPartition n) (f : Fin n → Bool) (i : Fin n) : Bool :=
  xor (copyOrientation l i) (f (copyParent l i))

theorem copyAssignment_satisfies {n : ℕ} (l : CopyPartition n) (f : Fin n → Bool) :
    copyPartitionPattern l (copyAssignment l f) := by
  intro i
  simp [copyAssignment, copyParent_idempotent, copyOrientation_parent]

theorem copyOrientation_satisfies {n : ℕ} (l : CopyPartition n) :
    copyPartitionPattern l (copyOrientation l) := by
  intro i
  simp [copyOrientation_parent]

theorem copyPartitionPattern_unique {n : ℕ} (l : CopyPartition n)
    (x y : Fin n → Bool) (hx : copyPartitionPattern l x) (hy : copyPartitionPattern l y)
    (hkeep : ∀ i, i ∉ copyDependent l → x i = y i) : x = y := by
  funext i
  rw [hx i, hy i, hkeep (copyParent l i) (parent_not_mem_copyDependent l i)]

theorem copyPartitionPattern_parent_eq_of_imp {n : ℕ} (l l' : CopyPartition n)
    (h : ∀ x, copyPartitionPattern l x → copyPartitionPattern l' x) (i : Fin n) :
    copyParent l (copyParent l' i) = copyParent l i := by
  by_contra hne
  have hzero := h (copyOrientation l) (copyOrientation_satisfies l) i
  let f : Fin n → Bool := fun j => decide (j = copyParent l i)
  have hone := h (copyAssignment l f) (copyAssignment_satisfies l f) i
  simp only [copyAssignment, f, decide_true, hne, decide_false] at hone
  cases h₁ : copyOrientation l i <;> cases h₂ : copyOrientation l' i <;>
    cases h₃ : copyOrientation l (copyParent l' i) <;>
    simp [h₁, h₂, h₃] at hzero hone

/-- The actual Boolean event determines its canonical signed partition. -/
theorem copyPartitionPattern_injective {n : ℕ} :
    Function.Injective (copyPartitionPattern (n := n)) := by
  intro l l' he
  have hforward : ∀ x, copyPartitionPattern l x → copyPartitionPattern l' x := by
    intro x hx
    rw [← he]
    exact hx
  have hbackward : ∀ x, copyPartitionPattern l' x → copyPartitionPattern l x := by
    intro x hx
    rw [he]
    exact hx
  have hp : copyParent l = copyParent l' := by
    funext i
    apply le_antisymm
    · rw [← copyPartitionPattern_parent_eq_of_imp l l' hforward i]
      exact copyParent_le l _
    · rw [← copyPartitionPattern_parent_eq_of_imp l' l hbackward i]
      exact copyParent_le l' _
  have hs : copyOrientation l = copyOrientation l' := by
    funext i
    have h := hforward _ (copyOrientation_satisfies l) i
    rw [← hp, copyOrientation_parent] at h
    simpa using h
  apply Subtype.ext
  exact Prod.ext hp hs

def copyPartitionRelation {n : ℕ} (l : CopyPartition n) (i : {i // i ∈ copyDependent l}) : Fin n → ℝ :=
  copyRelation (copySign (copyOrientation l i)) (copyParent l i) i

def copyPartitionSpace {n : ℕ} (l : CopyPartition n) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range (copyPartitionRelation l))

theorem copyPartitionRelation_pivot {n : ℕ} (l : CopyPartition n)
    (i j : {i // i ∈ copyDependent l}) : copyPartitionRelation l i j = if i = j then 1 else 0 := by
  have hp : j.val ≠ copyParent l i := by
    intro he
    exact parent_not_mem_copyDependent l i (he ▸ j.property)
  simp [copyPartitionRelation, copyRelation, Pi.single_apply, hp, Subtype.val_injective.eq_iff, eq_comm]

theorem copyPartitionRelations_independent {n : ℕ} (l : CopyPartition n) :
    LinearIndependent ℝ (copyPartitionRelation l) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have hj := congrFun hc j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    copyPartitionRelation_pivot, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using hj

theorem copyPartitionPattern_relation {n : ℕ} (l : CopyPartition n)
    (x : Fin n → Bool) (hx : copyPartitionPattern l x) :
    relationPattern (copyPartitionRelation l) x := by
  intro i
  exact copyRelation_zero_of_xor _ _ _ x (hx i)

theorem copyRelation_zero_iff_xor {n : ℕ} (a : Bool) (i j : Fin n) (x : Fin n → Bool) :
    (∑ k, copyRelation (copySign a) i j k * (if x k then (1 : ℝ) else -1)) = 0 ↔
      x j = xor a (x i) := by
  constructor
  · intro h
    change copyRelation (copySign a) i j ⬝ᵥ (fun k => if x k then (1 : ℝ) else -1) = 0 at h
    simp only [copyRelation, sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul,
      smul_eq_mul] at h
    apply signBool_injective
    change (if x j then (1 : ℝ) else -1) = (if xor a (x i) then (1 : ℝ) else -1)
    rw [sign_xor_eq]
    exact sub_eq_zero.mp h
  · exact copyRelation_zero_of_xor a i j x

theorem copyPartitionPattern_iff_relations {n : ℕ} (l : CopyPartition n) (x : Fin n → Bool) :
    copyPartitionPattern l x ↔ relationPattern (copyPartitionRelation l) x := by
  refine ⟨copyPartitionPattern_relation l x, ?_⟩
  intro hx i
  by_cases hi : copyParent l i = i
  · simp [hi, copyOrientation_root l i hi]
  · exact (copyRelation_zero_iff_xor _ _ _ x).mp (hx ⟨i, (mem_copyDependent l i).mpr hi⟩)

theorem dotProduct_zero_of_mem_span {ι Λ : Type*} [Fintype ι]
    (u : Λ → ι → ℝ) (x : ι → ℝ) (hux : ∀ l, u l ⬝ᵥ x = 0)
    (w : ι → ℝ) (hw : w ∈ Submodule.span ℝ (Set.range u)) : w ⬝ᵥ x = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨l, rfl⟩ := hw; exact hux l
  | zero => simp
  | add w z hw hz ihw ihz => simp only [add_dotProduct, ihw, ihz, add_zero]
  | smul a w hw ih => simp only [smul_dotProduct, ih, smul_zero]

theorem copyPartitionPattern_eq_of_space_eq {n : ℕ} (l l' : CopyPartition n)
    (he : copyPartitionSpace l = copyPartitionSpace l') :
    copyPartitionPattern l = copyPartitionPattern l' := by
  funext x
  apply propext
  rw [copyPartitionPattern_iff_relations, copyPartitionPattern_iff_relations]
  constructor
  · intro hx i
    have hm : copyPartitionRelation l' i ∈ copyPartitionSpace l :=
      he.symm ▸ Submodule.subset_span (Set.mem_range_self i)
    exact dotProduct_zero_of_mem_span (copyPartitionRelation l) _ hx _ hm
  · intro hx i
    have hm : copyPartitionRelation l i ∈ copyPartitionSpace l' :=
      he ▸ Submodule.subset_span (Set.mem_range_self i)
    exact dotProduct_zero_of_mem_span (copyPartitionRelation l') _ hx _ hm

/-- Arbitrary canonical signed block systems have different real relation
spaces. This replaces all finite-support checks for general corank. -/
theorem copyPartitionSpace_injective {n : ℕ} :
    Function.Injective (copyPartitionSpace (n := n)) := by
  intro l l' he
  exact copyPartitionPattern_injective (copyPartitionPattern_eq_of_space_eq l l' he)

theorem copyPartitionSpace_finrank {n : ℕ} (l : CopyPartition n) :
    Module.finrank ℝ (copyPartitionSpace l) = copyDefect l := by
  unfold copyPartitionSpace
  rw [finrank_span_eq_card (copyPartitionRelations_independent l)]
  simp only [copyDefect, Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem copyPartition_event_forces_rank_defect {n c : ℕ}
    (l : CopyPartition n) (M : Fin n → Fin c → Bool)
    (hM : columnEvent (copyPartitionPattern l) M) :
    (signMatrixRect M).rank + copyDefect l ≤ n := by
  have hrel : columnEvent (relationPattern (copyPartitionRelation l)) M :=
    fun j => copyPartitionPattern_relation l _ (hM j)
  have h := columnEvent_forces_rank_defect (copyPartitionRelation l)
    (copyPartitionRelations_independent l) M hrel
  have hc : Fintype.card {i // i ∈ copyDependent l} = (copyDependent l).card := by
    simp only [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simpa only [hc, copyDefect, Fintype.card_fin] using h

theorem copyLevel_event_forces_rank_defect {n k c : ℕ}
    (l : CopyLevelLabel n k) (M : Fin n → Fin c → Bool)
    (hM : columnEvent (copyPartitionPattern l.val) M) :
    (signMatrixRect M).rank + k ≤ n := by
  simpa only [l.property] using copyPartition_event_forces_rank_defect l.val M hM

end

end NearFair
