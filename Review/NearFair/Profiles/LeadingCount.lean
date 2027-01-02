module

public import Review.NearFair.Profiles.LeadingSupport

@[expose] public section

/-!
# Counting copy partitions by the number of active roots

Once the dependent rows and their active parents are fixed, a partition
is encoded by a map between these two sets and one bit per dependent row.
At `j` active roots this gives polynomial degree at most `k+j`.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

abbrev CopyRootCountLabel (n k j : ℕ) :=
  {l : CopyLevelLabel n k // (copyActiveRoots l.val).card = j}

def copyActiveRootSupport {n k j : ℕ} (l : CopyRootCountLabel n k j) :
    RowSupport n j := ⟨copyActiveRoots l.val.val, l.property⟩

def copyRootCountIndex {n k j : ℕ} (l : CopyRootCountLabel n k j) (i : Fin k) :
    Fin j :=
  ((copyActiveRootSupport l).val.orderIsoOfFin (copyActiveRootSupport l).property).symm
    ⟨copyParent l.val.val (selectedRows (copyLevelDependentSupport l.val) i),
      Finset.mem_image.mpr ⟨selectedRows (copyLevelDependentSupport l.val) i,
        (copyLevelDependentSupport l.val).val.orderEmbOfFin_mem
          (copyLevelDependentSupport l.val).property i, rfl⟩⟩

theorem selectedRows_copyRootCountIndex {n k j : ℕ} (l : CopyRootCountLabel n k j)
    (i : Fin k) :
    selectedRows (copyActiveRootSupport l) (copyRootCountIndex l i) =
      copyParent l.val.val (selectedRows (copyLevelDependentSupport l.val) i) :=
  congrArg Subtype.val
    (((copyActiveRootSupport l).val.orderIsoOfFin (copyActiveRootSupport l).property).apply_symm_apply _)

def copyRootCountCode {n k j : ℕ} (l : CopyRootCountLabel n k j) :
    RowSupport n k × RowSupport n j × (Fin k → Fin j) × (Fin k → Bool) :=
  (copyLevelDependentSupport l.val, copyActiveRootSupport l,
    copyRootCountIndex l,
    fun i => copyOrientation l.val.val (selectedRows (copyLevelDependentSupport l.val) i))

theorem copyRootCountCode_injective {n k j : ℕ} :
    Function.Injective (copyRootCountCode (n := n) (k := k) (j := j)) := by
  intro l l' he
  have hD : copyLevelDependentSupport l.val = copyLevelDependentSupport l'.val :=
    congrArg Prod.fst he
  have hR : copyActiveRootSupport l = copyActiveRootSupport l' :=
    congrArg (fun c : RowSupport n k × RowSupport n j × (Fin k → Fin j) × (Fin k → Bool) => c.2.1) he
  have hI : copyRootCountIndex l = copyRootCountIndex l' :=
    congrArg (fun c : RowSupport n k × RowSupport n j × (Fin k → Fin j) × (Fin k → Bool) => c.2.2.1) he
  have hS := congrArg
    (fun c : RowSupport n k × RowSupport n j × (Fin k → Fin j) × (Fin k → Bool) => c.2.2.2) he
  apply Subtype.ext
  apply copyLevelCode_injective
  apply Prod.ext hD
  apply Prod.ext
  · funext i
    change copyParent l.val.val (selectedRows (copyLevelDependentSupport l.val) i) =
      copyParent l'.val.val (selectedRows (copyLevelDependentSupport l'.val) i)
    rw [← selectedRows_copyRootCountIndex, ← selectedRows_copyRootCountIndex, hR, hI]
  · exact hS

theorem card_copyRootCountLabel_le (n k j : ℕ) :
    Fintype.card (CopyRootCountLabel n k j) ≤
      n.choose k * n.choose j * j ^ k * 2 ^ k := by
  have hc := Fintype.card_le_of_injective
    (copyRootCountCode (n := n) (k := k) (j := j)) copyRootCountCode_injective
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, card_rowSupport, Nat.mul_assoc] using hc

theorem card_copyRootCountLabel_le_pow (n k j : ℕ) :
    Fintype.card (CopyRootCountLabel n k j) ≤ 2 ^ k * j ^ k * n ^ (k+j) := by
  apply (card_copyRootCountLabel_le n k j).trans
  calc
    n.choose k * n.choose j * j ^ k * 2 ^ k ≤
        n ^ k * n ^ j * j ^ k * 2 ^ k := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.choose_le_pow n k) (Nat.choose_le_pow n j)))
    _ = _ := by rw [pow_add]; ring

abbrev BadCopyLevelLabel (n k : ℕ) :=
  {l : CopyLevelLabel n k // ¬ CopyPairsOnly l.val}

def badCopyRootCountCode {n k : ℕ} (l : BadCopyLevelLabel n k) :
    Σ j : Fin k, CopyRootCountLabel n k j :=
  ⟨⟨(copyActiveRoots l.val.val).card, by
      simpa only [l.val.property] using card_copyActiveRoots_lt_of_not_pairs l.val.val l.property⟩,
    l.val, rfl⟩

theorem badCopyRootCountCode_injective {n k : ℕ} :
    Function.Injective (badCopyRootCountCode (n := n) (k := k)) := by
  intro l l' he
  apply Subtype.ext
  exact congrArg (fun t : Σ j : Fin k, CopyRootCountLabel n k j => t.2.val) he

theorem card_badCopyLevelLabel_le (n k : ℕ) (hn : 1 ≤ n) :
    Fintype.card (BadCopyLevelLabel n k) ≤
      k * 2 ^ k * k ^ k * n ^ (2*k-1) := by
  have hc := Fintype.card_le_of_injective
    (badCopyRootCountCode (n := n) (k := k)) badCopyRootCountCode_injective
  rw [Fintype.card_sigma] at hc
  apply hc.trans
  calc
    (∑ j : Fin k, Fintype.card (CopyRootCountLabel n k j)) ≤
        ∑ _j : Fin k, 2 ^ k * k ^ k * n ^ (2*k-1) := by
      apply Finset.sum_le_sum
      intro j _
      apply (card_copyRootCountLabel_le_pow n k j).trans
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left j.isLt.le _)
      · exact Nat.pow_le_pow_right hn (by omega)
    _ = k * 2 ^ k * k ^ k * n ^ (2*k-1) := by
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring

end

end NearFair
