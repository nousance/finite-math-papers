module

public import Review.NearFair.CopyPartitionCount
public import Review.NearFair.CopyPartitionOrientations

@[expose] public section

/-!
# The active coordinates of a canonical copy partition

The active support is the union of the nonroots and their parents.  It
has at most twice the defect.  Its cardinality loses one precisely when
two nonroots have the same parent.  These are the finite combinatorial
facts used to discard lower-degree partition types in crossover limits.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

def copyActiveRoots {n : ℕ} (l : CopyPartition n) : Finset (Fin n) :=
  (copyDependent l).image (copyParent l)

def copyActiveSupport {n : ℕ} (l : CopyPartition n) : Finset (Fin n) :=
  copyDependent l ∪ copyActiveRoots l

theorem copyDependent_disjoint_activeRoots {n : ℕ} (l : CopyPartition n) :
    Disjoint (copyDependent l) (copyActiveRoots l) := by
  apply Finset.disjoint_left.mpr
  intro i hi hroot
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hroot
  exact parent_not_mem_copyDependent l j hi

theorem card_copyActiveRoots_le {n : ℕ} (l : CopyPartition n) :
    (copyActiveRoots l).card ≤ copyDefect l :=
  Finset.card_image_le

theorem card_copyActiveSupport {n : ℕ} (l : CopyPartition n) :
    (copyActiveSupport l).card = copyDefect l + (copyActiveRoots l).card := by
  exact Finset.card_union_of_disjoint (copyDependent_disjoint_activeRoots l)

theorem card_copyActiveSupport_le {n : ℕ} (l : CopyPartition n) :
    (copyActiveSupport l).card ≤ 2 * copyDefect l := by
  rw [card_copyActiveSupport, two_mul]
  exact Nat.add_le_add_left (card_copyActiveRoots_le l) _

theorem copyPartitionPattern_depends_on_activeSupport {n : ℕ} (l : CopyPartition n)
    {x y : Fin n → Bool} (hxy : ∀ i ∈ copyActiveSupport l, x i = y i) :
    copyPartitionPattern l x ↔ copyPartitionPattern l y := by
  have hchange (a b : Fin n → Bool)
      (hab : ∀ i ∈ copyActiveSupport l, a i = b i)
      (ha : copyPartitionPattern l a) : copyPartitionPattern l b := by
    intro i
    by_cases hi : i ∈ copyDependent l
    · have hip : copyParent l i ∈ copyActiveRoots l :=
        Finset.mem_image.mpr ⟨i, hi, rfl⟩
      rw [← hab i (Finset.mem_union_left _ hi),
        ← hab (copyParent l i) (Finset.mem_union_right _ hip)]
      exact ha i
    · have hr : copyParent l i = i := by simpa using hi
      simp [copyOrientation_root l i hr, hr]
  exact ⟨hchange x y hxy, hchange y x (fun i hi => (hxy i hi).symm)⟩

theorem copyPartitionPattern_complement {n : ℕ} (l : CopyPartition n)
    (x : Fin n → Bool) :
    copyPartitionPattern l (fun i => !(x i)) ↔ copyPartitionPattern l x := by
  unfold copyPartitionPattern
  apply forall_congr'
  intro i
  dsimp only
  cases copyOrientation l i <;> cases x i <;> cases x (copyParent l i) <;> decide

/-- Every active block has exactly two entries. -/
def CopyPairsOnly {n : ℕ} (l : CopyPartition n) : Prop :=
  Set.InjOn (copyParent l) (copyDependent l)

theorem copyPairsOnly_iff_card_activeRoots {n : ℕ} (l : CopyPartition n) :
    CopyPairsOnly l ↔ (copyActiveRoots l).card = copyDefect l := by
  exact Finset.card_image_iff.symm

theorem card_copyActiveRoots_lt_of_not_pairs {n : ℕ} (l : CopyPartition n)
    (h : ¬ CopyPairsOnly l) : (copyActiveRoots l).card < copyDefect l := by
  exact lt_of_le_of_ne (card_copyActiveRoots_le l)
    (fun he => h ((copyPairsOnly_iff_card_activeRoots l).mpr he))

end

end NearFair
