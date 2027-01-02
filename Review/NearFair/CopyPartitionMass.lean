module

public import Review.NearFair.CopyPartitions

@[expose] public section

/-!
# Exact fair mass of every signed copy partition

The genuine solutions are in bijection with the independent signs at
the block roots. Thus every label at defect k has fair column mass 2^-k.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

abbrev CopyRoot {n : ℕ} (l : CopyPartition n) := {i // i ∉ copyDependent l}

def copyRootAssignment {n : ℕ} (l : CopyPartition n) (f : CopyRoot l → Bool) (i : Fin n) : Bool :=
  xor (copyOrientation l i) (f ⟨copyParent l i, parent_not_mem_copyDependent l i⟩)

theorem copyRootAssignment_satisfies {n : ℕ} (l : CopyPartition n) (f : CopyRoot l → Bool) :
    copyPartitionPattern l (copyRootAssignment l f) := by
  intro i
  simp [copyRootAssignment, copyParent_idempotent, copyOrientation_parent]

def copyPatternEquiv {n : ℕ} (l : CopyPartition n) :
    {x : Fin n → Bool // copyPartitionPattern l x} ≃ (CopyRoot l → Bool) where
  toFun x i := x.val i
  invFun f := ⟨copyRootAssignment l f, copyRootAssignment_satisfies l f⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact (x.property i).symm
  right_inv f := by
    funext i
    have hp : copyParent l i.val = i.val := by simpa using i.property
    simp only [copyRootAssignment, copyOrientation_root l i hp, Bool.false_xor]
    congr 1
    exact Subtype.ext hp

theorem copyDefect_le {n : ℕ} (l : CopyPartition n) : copyDefect l ≤ n := by
  have h := card_le_card (subset_univ (copyDependent l))
  simpa only [card_univ, Fintype.card_fin, copyDefect] using h

theorem card_copyRoot {n : ℕ} (l : CopyPartition n) : Fintype.card (CopyRoot l) = n - copyDefect l := by
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_fin, Fintype.card_subtype, Finset.filter_mem_eq_inter,
    Finset.univ_inter, copyDefect]

theorem card_copyPartitionPattern {n : ℕ} (l : CopyPartition n) :
    Fintype.card {x : Fin n → Bool // copyPartitionPattern l x} = 2 ^ (n - copyDefect l) := by
  rw [Fintype.card_congr (copyPatternEquiv l), Fintype.card_fun, Fintype.card_bool, card_copyRoot]

theorem copyPartition_mass_half {n : ℕ} (l : CopyPartition n) :
    columnMass (1 / 2) (copyPartitionPattern l) = (1 / 2 : ℝ) ^ copyDefect l := by
  have hc : ((univ : Finset (Fin n → Bool)).filter (copyPartitionPattern l)).card =
      2 ^ (n - copyDefect l) := by
    rw [← Fintype.card_subtype]
    exact card_copyPartitionPattern l
  rw [columnMass_half, hc, Fintype.card_fin]
  push_cast
  calc
    (2 : ℝ) ^ (n - copyDefect l) * (1 / 2 : ℝ) ^ n =
        (2 : ℝ) ^ (n - copyDefect l) *
          ((1 / 2 : ℝ) ^ (n - copyDefect l) * (1 / 2 : ℝ) ^ copyDefect l) := by
      rw [← pow_add, Nat.sub_add_cancel (copyDefect_le l)]
    _ = ((2 : ℝ) * (1 / 2)) ^ (n - copyDefect l) * (1 / 2 : ℝ) ^ copyDefect l := by
      rw [mul_pow]
      ring
    _ = _ := by norm_num

theorem copyLevel_mass_half {n k : ℕ} (l : CopyLevelLabel n k) :
    columnMass (1 / 2) (copyPartitionPattern l.val) = (1 / 2 : ℝ) ^ k := by
  rw [copyPartition_mass_half, l.property]

end

end NearFair
