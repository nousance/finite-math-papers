module

public import Review.NearFair.CopyPartitionOrientations

@[expose] public section

/-!
# Deleting and adding the last element of a canonical partition

The parent map is the least element of each block. Its last element is
either a singleton or is attached to one of the existing roots.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

abbrev UnsignedRoot {n : ℕ} (r : UnsignedCopyPartition n) := {i : Fin n // r.val i = i}

def unsignedRestrict {n : ℕ} (r : UnsignedCopyPartition (n + 1)) : UnsignedCopyPartition n := by
  let f : Fin n → Fin n := fun i => ⟨(r.val i.castSucc).val,
    lt_of_le_of_lt (r.property.2 i.castSucc) i.isLt⟩
  have hf (i : Fin n) : (f i).castSucc = r.val i.castSucc := Fin.ext rfl
  refine ⟨f, ?_, ?_⟩
  · intro i
    apply Fin.castSucc_injective
    rw [hf, hf, r.property.1]
  · intro i
    exact r.property.2 i.castSucc

theorem unsignedRestrict_castSucc {n : ℕ} (r : UnsignedCopyPartition (n + 1)) (i : Fin n) :
    ((unsignedRestrict r).val i).castSucc = r.val i.castSucc := Fin.ext rfl

def unsignedExtendParent {n : ℕ} (r : UnsignedCopyPartition n) (t : Option (UnsignedRoot r)) :
    Fin (n + 1) → Fin (n + 1) :=
  Fin.lastCases (match t with | none => Fin.last n | some i => i.val.castSucc)
    (fun i => (r.val i).castSucc)

@[simp] theorem unsignedExtendParent_castSucc {n : ℕ} (r : UnsignedCopyPartition n)
    (t : Option (UnsignedRoot r)) (i : Fin n) :
    unsignedExtendParent r t i.castSucc = (r.val i).castSucc := by simp [unsignedExtendParent]

@[simp] theorem unsignedExtendParent_last {n : ℕ} (r : UnsignedCopyPartition n)
    (t : Option (UnsignedRoot r)) :
    unsignedExtendParent r t (Fin.last n) =
      (match t with | none => Fin.last n | some i => i.val.castSucc) := by simp [unsignedExtendParent]

def unsignedExtend {n : ℕ} (r : UnsignedCopyPartition n) (t : Option (UnsignedRoot r)) :
    UnsignedCopyPartition (n + 1) := by
  refine ⟨unsignedExtendParent r t, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases t with
      | none => simp
      | some j => simp [j.property]
    · simp [r.property.1]
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Fin.le_last _
    · simpa only [unsignedExtendParent_castSucc, Fin.castSucc_le_castSucc_iff] using r.property.2 j

@[simp] theorem unsignedExtend_castSucc {n : ℕ} (r : UnsignedCopyPartition n)
    (t : Option (UnsignedRoot r)) (i : Fin n) :
    (unsignedExtend r t).val i.castSucc = (r.val i).castSucc := unsignedExtendParent_castSucc r t i

@[simp] theorem unsignedExtend_last {n : ℕ} (r : UnsignedCopyPartition n)
    (t : Option (UnsignedRoot r)) :
    (unsignedExtend r t).val (Fin.last n) =
      (match t with | none => Fin.last n | some i => i.val.castSucc) := unsignedExtendParent_last r t

theorem unsignedRestrict_extend {n : ℕ} (r : UnsignedCopyPartition n) (t : Option (UnsignedRoot r)) :
    unsignedRestrict (unsignedExtend r t) = r := by
  apply Subtype.ext
  funext i
  apply Fin.castSucc_injective
  rw [unsignedRestrict_castSucc, unsignedExtend_castSucc]

theorem unsignedPartition_ext_last {n : ℕ} (r s : UnsignedCopyPartition (n + 1))
    (hrest : unsignedRestrict r = unsignedRestrict s) (hlast : r.val (Fin.last n) = s.val (Fin.last n)) :
    r = s := by
  apply Subtype.ext
  funext i
  refine Fin.lastCases hlast (fun j => ?_) i
  have he := congrArg (fun t : UnsignedCopyPartition n => (t.val j).castSucc) hrest
  simpa only [unsignedRestrict_castSucc] using he

theorem unsignedCopyDefect_eq_sum {n : ℕ} (r : UnsignedCopyPartition n) :
    unsignedCopyDefect r = ∑ i : Fin n, if r.val i ≠ i then (1 : ℕ) else 0 := by
  unfold unsignedCopyDefect
  rw [Finset.sum_boole]
  rfl

theorem unsignedExtend_defect_none {n : ℕ} (r : UnsignedCopyPartition n) :
    unsignedCopyDefect (unsignedExtend r none) = unsignedCopyDefect r := by
  rw [unsignedCopyDefect_eq_sum, Fin.sum_univ_castSucc, unsignedCopyDefect_eq_sum]
  simp only [unsignedExtend_castSucc, Fin.castSucc_inj, unsignedExtend_last,
    ne_eq, not_true_eq_false, ite_false, add_zero]

theorem unsignedExtend_defect_some {n : ℕ} (r : UnsignedCopyPartition n) (j : UnsignedRoot r) :
    unsignedCopyDefect (unsignedExtend r (some j)) = unsignedCopyDefect r + 1 := by
  rw [unsignedCopyDefect_eq_sum, Fin.sum_univ_castSucc, unsignedCopyDefect_eq_sum]
  simp only [unsignedExtend_castSucc, Fin.castSucc_inj, unsignedExtend_last,
    Fin.castSucc_ne_last, ne_eq, not_false_eq_true, ite_true]

theorem card_unsignedRoot {n : ℕ} (r : UnsignedCopyPartition n) :
    Fintype.card (UnsignedRoot r) = n - unsignedCopyDefect r := by
  let e : UnsignedRoot r ≃ {i : Fin n // ¬r.val i ≠ i} :=
    Equiv.subtypeEquivRight (fun _ => by tauto)
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_fin]
  rw [Fintype.card_subtype]
  rfl

theorem unsignedRestrict_defect {n : ℕ} (r : UnsignedCopyPartition (n + 1)) :
    unsignedCopyDefect r = unsignedCopyDefect (unsignedRestrict r) +
      if r.val (Fin.last n) = Fin.last n then 0 else 1 := by
  rw [unsignedCopyDefect_eq_sum, Fin.sum_univ_castSucc, unsignedCopyDefect_eq_sum]
  have he (i : Fin n) : r.val i.castSucc = i.castSucc ↔ (unsignedRestrict r).val i = i := by
    rw [← unsignedRestrict_castSucc, Fin.castSucc_inj]
  simp only [ne_eq, he, ite_not]

theorem unsignedExtend_injective {n : ℕ} (r : UnsignedCopyPartition n) :
    Function.Injective (unsignedExtend r) := by
  intro a b he
  have hl := congrArg (fun s : UnsignedCopyPartition (n + 1) => s.val (Fin.last n)) he
  rw [unsignedExtend_last, unsignedExtend_last] at hl
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some j => exact (Fin.castSucc_ne_last j.val hl.symm).elim
  | some i =>
      cases b with
      | none => exact (Fin.castSucc_ne_last i.val hl).elim
      | some j => exact congrArg some (Subtype.ext (Fin.castSucc_injective n hl))

theorem unsignedRestrict_reconstruct_none {n : ℕ} (r : UnsignedCopyPartition (n + 1))
    (hlast : r.val (Fin.last n) = Fin.last n) :
    unsignedExtend (unsignedRestrict r) none = r := by
  apply unsignedPartition_ext_last
  · exact unsignedRestrict_extend _ _
  · simpa only [unsignedExtend_last] using hlast.symm

theorem unsignedRestrict_reconstruct_some {n : ℕ} (r : UnsignedCopyPartition (n + 1))
    (hlast : r.val (Fin.last n) ≠ Fin.last n) :
    ∃ j : UnsignedRoot (unsignedRestrict r), unsignedExtend (unsignedRestrict r) (some j) = r := by
  have hjn : (r.val (Fin.last n)).val < n := by
    have hle := (r.val (Fin.last n)).isLt
    have hne : (r.val (Fin.last n)).val ≠ n := fun he => hlast (Fin.ext he)
    omega
  let j : Fin n := ⟨(r.val (Fin.last n)).val, hjn⟩
  have hj : j.castSucc = r.val (Fin.last n) := Fin.ext rfl
  have hjroot : (unsignedRestrict r).val j = j := by
    apply Fin.castSucc_injective
    rw [unsignedRestrict_castSucc, hj, r.property.1]
  refine ⟨⟨j, hjroot⟩, ?_⟩
  apply unsignedPartition_ext_last
  · exact unsignedRestrict_extend _ _
  · simpa only [unsignedExtend_last] using hj

end

end NearFair
