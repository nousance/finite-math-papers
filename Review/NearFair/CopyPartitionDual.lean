module

public import Review.NearFair.CopyPartitionMass

@[expose] public section

/-!
# Dual coordinates on the roots of a copy partition

The root projection annihilates every elementary copy relation. It cannot
increase support size. These facts identify the copy subspace inside a
larger motif space and make the higher-corank uniqueness argument exact.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def copyRootVector {n : ℕ} (l : CopyPartition n) (r : CopyRoot l) (i : Fin n) : ℝ :=
  if copyParent l i = r.val then copySign (copyOrientation l i) else 0

def copyRootProjection {n : ℕ} (l : CopyPartition n) (w : Fin n → ℝ) : CopyRoot l → ℝ :=
  fun r => w ⬝ᵥ copyRootVector l r

theorem copyRootVector_at_root {n : ℕ} (l : CopyPartition n) (r s : CopyRoot l) :
    copyRootVector l r s = if s = r then 1 else 0 := by
  have hs : copyParent l s.val = s.val := by simpa using s.property
  simp only [copyRootVector, hs, copyOrientation_root l s hs, copySign, Bool.false_eq_true, ite_false]
  simp only [Subtype.val_injective.eq_iff]

theorem copyPartitionRelation_dot_rootVector {n : ℕ} (l : CopyPartition n)
    (i : {i // i ∈ copyDependent l}) (r : CopyRoot l) :
    copyPartitionRelation l i ⬝ᵥ copyRootVector l r = 0 := by
  simp only [copyPartitionRelation, copyRelation, sub_dotProduct, smul_dotProduct,
    single_dotProduct, one_mul, smul_eq_mul]
  simp only [copyRootVector, copyParent_idempotent, copyOrientation_parent]
  by_cases hi : copyParent l i = r.val
  · simp [hi, copySign]
  · simp [hi]

theorem copyPartitionSpace_dot_rootVector {n : ℕ} (l : CopyPartition n)
    (w : Fin n → ℝ) (hw : w ∈ copyPartitionSpace l) (r : CopyRoot l) :
    w ⬝ᵥ copyRootVector l r = 0 :=
  dotProduct_zero_of_mem_span (copyPartitionRelation l) _
    (fun i => copyPartitionRelation_dot_rootVector l i r) w hw

theorem copyRootProjection_of_mem {n : ℕ} (l : CopyPartition n)
    (w : Fin n → ℝ) (hw : w ∈ copyPartitionSpace l) : copyRootProjection l w = 0 := by
  funext r
  exact copyPartitionSpace_dot_rootVector l w hw r

theorem copyPartitionSpace_eq_zero_of_dependent_zero {n : ℕ} (l : CopyPartition n)
    (w : Fin n → ℝ) (hw : w ∈ copyPartitionSpace l)
    (hz : ∀ i ∈ copyDependent l, w i = 0) : w = 0 := by
  funext i
  by_cases hi : i ∈ copyDependent l
  · exact hz i hi
  · let r : CopyRoot l := ⟨i, hi⟩
    have hd := copyPartitionSpace_dot_rootVector l w hw r
    have he : w ⬝ᵥ copyRootVector l r = w i := by
      unfold dotProduct
      rw [sum_eq_single i]
      · rw [show copyRootVector l r i = 1 from by simpa only [ite_true] using copyRootVector_at_root l r r]
        exact mul_one _
      · intro j _ hji
        by_cases hj : j ∈ copyDependent l
        · rw [hz j hj, zero_mul]
        · have hp : copyParent l j = j := by simpa using hj
          simp [copyRootVector, hp, r, hji]
      · simp
    exact he.symm.trans hd

theorem copyRootProjection_add {n : ℕ} (l : CopyPartition n) (u v : Fin n → ℝ) :
    copyRootProjection l (u + v) = copyRootProjection l u + copyRootProjection l v := by
  funext r
  exact add_dotProduct u v (copyRootVector l r)

theorem copyRootProjection_smul {n : ℕ} (l : CopyPartition n) (a : ℝ) (v : Fin n → ℝ) :
    copyRootProjection l (a • v) = a • copyRootProjection l v := by
  funext r
  exact smul_dotProduct a v (copyRootVector l r)

def rootParent {n : ℕ} (l : CopyPartition n) (i : Fin n) : CopyRoot l :=
  ⟨copyParent l i, parent_not_mem_copyDependent l i⟩

theorem copyRootProjection_support_subset {n : ℕ} (l : CopyPartition n) (w : Fin n → ℝ) :
    realSupport (copyRootProjection l w) ⊆ (realSupport w).image (rootParent l) := by
  intro r hr
  have hne : copyRootProjection l w r ≠ 0 := (mem_realSupport _ r).mp hr
  by_contra hnot
  apply hne
  unfold copyRootProjection dotProduct
  apply sum_eq_zero
  intro i _
  by_cases hwi : w i = 0
  · rw [hwi, zero_mul]
  · have hp : copyParent l i ≠ r.val := by
      intro he
      apply hnot
      exact mem_image.mpr ⟨i, (mem_realSupport w i).mpr hwi, Subtype.ext he⟩
    simp [copyRootVector, hp]

theorem copyRootProjection_support_card_le {n : ℕ} (l : CopyPartition n) (w : Fin n → ℝ) :
    (realSupport (copyRootProjection l w)).card ≤ (realSupport w).card :=
  (card_le_card (copyRootProjection_support_subset l w)).trans card_image_le

theorem copyRootProjection_embeddedRelation {n : ℕ} {κ : Type*} [Fintype κ]
    (l : CopyPartition n) (e : κ ↪ CopyRoot l) (a : κ → ℝ) :
    copyRootProjection l (embeddedRelation (e.trans ⟨Subtype.val, Subtype.val_injective⟩) a) =
      embeddedRelation e a := by
  funext r
  change (∑ i, a i • Pi.single ((e i).val) 1) ⬝ᵥ copyRootVector l r = embeddedRelation e a r
  simp only [sum_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul,
    copyRootVector_at_root, embeddedRelation, Finset.sum_apply, Pi.smul_apply]
  apply sum_congr rfl
  intro i _
  simp [Pi.single_apply, eq_comm]

theorem copyPartitionRelation_sparse {n : ℕ} (l : CopyPartition n)
    (i : {i // i ∈ copyDependent l}) : (realSupport (copyPartitionRelation l i)).card ≤ 2 := by
  rw [copyPartitionRelation, realSupport_copyRelation _ (copySign_ne_zero _) _ _
    ((mem_copyDependent l i).mp i.property)]
  rw [Finset.card_pair ((mem_copyDependent l i).mp i.property)]

end

end NearFair
