module

public import Review.NearFair.CopyPartitions
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Polynomial counting of canonical labels at fixed defect

Only the `k` nonroot rows, their parents and their signs need encoding.
This gives an explicit bound `2^k n^(2k)` without enumerating all set
partitions or identifying signed relation spaces by a hypothesis.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem copyPartition_eq_of_dependent_data {n : ℕ} (l l' : CopyPartition n)
    (hD : copyDependent l = copyDependent l')
    (hp : ∀ i ∈ copyDependent l, copyParent l i = copyParent l' i)
    (hs : ∀ i ∈ copyDependent l, copyOrientation l i = copyOrientation l' i) : l = l' := by
  have hparent : copyParent l = copyParent l' := by
    funext i
    by_cases hi : i ∈ copyDependent l
    · exact hp i hi
    · have hi' : i ∉ copyDependent l' := hD ▸ hi
      have hli : copyParent l i = i := by simpa using hi
      have hl'i : copyParent l' i = i := by simpa using hi'
      exact hli.trans hl'i.symm
  have hsign : copyOrientation l = copyOrientation l' := by
    funext i
    by_cases hi : i ∈ copyDependent l
    · exact hs i hi
    · have hi' : i ∉ copyDependent l' := hD ▸ hi
      have hli : copyParent l i = i := by simpa using hi
      have hl'i : copyParent l' i = i := by simpa using hi'
      rw [copyOrientation_root l i hli, copyOrientation_root l' i hl'i]
  apply Subtype.ext
  exact Prod.ext hparent hsign

def copyLevelDependentSupport {n k : ℕ} (l : CopyLevelLabel n k) : RowSupport n k :=
  ⟨copyDependent l.val, l.property⟩

def copyLevelCode {n k : ℕ} (l : CopyLevelLabel n k) :
    RowSupport n k × ((Fin k → Fin n) × (Fin k → Bool)) :=
  (copyLevelDependentSupport l,
    (fun i => copyParent l.val (selectedRows (copyLevelDependentSupport l) i)),
    (fun i => copyOrientation l.val (selectedRows (copyLevelDependentSupport l) i)))

theorem copyLevelCode_injective {n k : ℕ} :
    Function.Injective (copyLevelCode (n := n) (k := k)) := by
  intro l l' he
  have hs : copyLevelDependentSupport l = copyLevelDependentSupport l' := congrArg Prod.fst he
  have hD : copyDependent l.val = copyDependent l'.val := congrArg Subtype.val hs
  have hpc := congrArg (fun c : RowSupport n k × ((Fin k → Fin n) × (Fin k → Bool)) => c.2.1) he
  have hsc := congrArg (fun c : RowSupport n k × ((Fin k → Fin n) × (Fin k → Bool)) => c.2.2) he
  apply Subtype.ext
  apply copyPartition_eq_of_dependent_data l.val l'.val hD
  · intro i hi
    have hrange : i ∈ Set.range (selectedRows (copyLevelDependentSupport l)) := by
      change i ∈ Set.range ((copyLevelDependentSupport l).val.orderEmbOfFin
        (copyLevelDependentSupport l).property)
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨j, rfl⟩ := hrange
    have hj := congrFun hpc j
    change copyParent l.val (selectedRows (copyLevelDependentSupport l) j) =
      copyParent l'.val (selectedRows (copyLevelDependentSupport l') j) at hj
    rwa [← hs] at hj
  · intro i hi
    have hrange : i ∈ Set.range (selectedRows (copyLevelDependentSupport l)) := by
      change i ∈ Set.range ((copyLevelDependentSupport l).val.orderEmbOfFin
        (copyLevelDependentSupport l).property)
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨j, rfl⟩ := hrange
    have hj := congrFun hsc j
    change copyOrientation l.val (selectedRows (copyLevelDependentSupport l) j) =
      copyOrientation l'.val (selectedRows (copyLevelDependentSupport l') j) at hj
    rwa [← hs] at hj

theorem card_copyLevelLabel_le (n k : ℕ) :
    Fintype.card (CopyLevelLabel n k) ≤ 2 ^ k * n ^ (2 * k) := by
  have hc := Fintype.card_le_of_injective (copyLevelCode (n := n) (k := k)) copyLevelCode_injective
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    card_rowSupport] at hc
  apply hc.trans
  calc
    n.choose k * (n ^ k * 2 ^ k) ≤ n ^ k * (n ^ k * 2 ^ k) :=
      Nat.mul_le_mul_right _ (Nat.choose_le_pow n k)
    _ = 2 ^ k * n ^ (2 * k) := by rw [two_mul, pow_add]; ring

end

end NearFair
