module
public import Review.NearFair.CopyPartitionMass
public import Review.NearFair.General.RectangularDeterministic
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

def copyRootIndex {n : ℕ} (l : CopyPartition n) (i : Fin n) : CopyRoot l :=
  ⟨copyParent l i, parent_not_mem_copyDependent l i⟩

theorem copyRoot_parent {n : ℕ} (l : CopyPartition n) (i : CopyRoot l) :
    copyParent l i = i := by simpa using i.property

def CopyStructure {m n : ℕ} (r : CopyPartition m) (c : CopyPartition n)
    (W : Fin m → Fin n → Bool) : Prop :=
  columnEvent (copyPartitionPattern r) W ∧ columnEvent (copyPartitionPattern c) (fun j i => W i j)

def copyCore {m n : ℕ} (r : CopyPartition m) (c : CopyPartition n)
    (W : Fin m → Fin n → Bool) : CopyRoot r → CopyRoot c → Bool := fun i j => W i j

def RowCopyMaximal {m n : ℕ} (r : CopyPartition m) (W : Fin m → Fin n → Bool) : Prop :=
  ∀ i j s, SignedCopy W i j s → copyParent r i = copyParent r j

def MaximalCopyStructure {m n : ℕ} (r : CopyPartition m) (c : CopyPartition n)
    (W : Fin m → Fin n → Bool) : Prop :=
  CopyStructure r c W ∧ RowCopyMaximal r W ∧ RowCopyMaximal c (fun j i => W i j)

theorem copyStructure_entry {m n : ℕ} (r : CopyPartition m) (c : CopyPartition n)
    (W : Fin m → Fin n → Bool) (hW : CopyStructure r c W) (i : Fin m) (j : Fin n) :
    W i j = xor (copyOrientation r i)
      (xor (copyOrientation c j) (copyCore r c W (copyRootIndex r i) (copyRootIndex c j))) := by
  calc W i j = xor (copyOrientation r i) (W (copyParent r i) j) := hW.1 j i
    _ = _ := congrArg (xor (copyOrientation r i)) (hW.2 (copyParent r i) j)

theorem copyStructure_unique_completion {m n : ℕ} (r : CopyPartition m) (c : CopyPartition n)
    (W V : Fin m → Fin n → Bool) (hW : CopyStructure r c W) (hV : CopyStructure r c V)
    (hcore : copyCore r c W = copyCore r c V) : W = V := by
  funext i j
  rw [copyStructure_entry r c W hW i j, copyStructure_entry r c V hV i j, hcore]

theorem rank_row_retract {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
    (A : Matrix ι κ ℝ) (e : ρ → ι) (parent : ι → ρ) (c : ι → ℝ)
    (hrow : ∀ i, A i = c i • A (e (parent i))) :
    (A.submatrix e id).rank = A.rank := by
  apply UniformCorank.rank_eq_of_ker_mulVecLin_eq A
  ext x
  change ((A.submatrix e id) *ᵥ x = 0) ↔ A *ᵥ x = 0
  constructor
  · intro hx
    funext i
    change A i ⬝ᵥ x = 0
    rw [hrow i, smul_dotProduct]
    have hi := congrFun hx (parent i)
    change A (e (parent i)) ⬝ᵥ x = 0 at hi
    rw [hi, smul_zero]
  · intro hx
    funext i
    exact congrFun hx (e i)

theorem noProportionalRows_col_retract {ι κ ρ : Type*}
    (A : Matrix ι κ ℝ) (e : ρ → κ) (parent : κ → ρ) (c : κ → ℝ)
    (hcol : ∀ j, A.transpose j = c j • A.transpose (e (parent j)))
    (hA : NoProportionalRows A) : NoProportionalRows (A.submatrix id e) := by
  intro i j hij a hcopy
  apply hA i j hij a
  funext k
  have hi := congrFun (hcol k) i
  have hj := congrFun (hcol k) j
  have he := congrFun hcopy (parent k)
  change A i k = c k * A i (e (parent k)) at hi
  change A j k = c k * A j (e (parent k)) at hj
  change A i (e (parent k)) = a * A j (e (parent k)) at he
  change A i k = a * A j k
  rw [hi, hj, he]
  ring

theorem copyStructure_rank_eq {m n : ℕ} (r : CopyPartition m) (c : CopyPartition n)
    (W : Fin m → Fin n → Bool) (hW : CopyStructure r c W) :
    (signMatrixRect (copyCore r c W)).rank = (signMatrixRect W).rank := by
  have hr := rank_row_retract (signMatrixRect W) Subtype.val (copyRootIndex r)
    (fun i => copySign (copyOrientation r i)) (fun i =>
      signMatrix_rows_proportional_of_xor W (copyOrientation r i) (copyParent r i) i (fun j => hW.1 j i))
  let A : Matrix (CopyRoot r) (Fin n) ℝ := (signMatrixRect W).submatrix Subtype.val id
  have hc := rank_row_retract A.transpose Subtype.val (copyRootIndex c)
    (fun j => copySign (copyOrientation c j)) (fun j =>
      signMatrix_rows_proportional_of_xor (fun j (i : CopyRoot r) => W i j)
        (copyOrientation c j) (copyParent c j) j (fun i => hW.2 i j))
  have hc' : (signMatrixRect (copyCore r c W)).rank = A.rank := by
    have he : A.transpose.submatrix (Subtype.val : CopyRoot c → Fin n) id =
        (signMatrixRect (copyCore r c W)).transpose := rfl
    rw [he, rank_transpose, rank_transpose] at hc
    exact hc
  exact hc'.trans hr

theorem proportional_sign_rows_are_copies_general {ι κ : Type*}
    (W : ι → κ → Bool) (i j : ι) (a : ℝ)
    (h : signMatrixRect W j = a • signMatrixRect W i) : ∃ s, SignedCopy W i j s := by
  classical
  by_cases hn : Nonempty κ
  · obtain ⟨k⟩ := hn
    have hk := congrFun h k
    change (if W j k then (1 : ℝ) else -1) = a * (if W i k then 1 else -1) at hk
    have ha : a = 1 ∨ a = -1 := by
      cases hj : W j k <;> cases hi : W i k <;> norm_num [hj, hi] at hk
      all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
    rcases ha with rfl | rfl
    · refine ⟨false, fun t => ?_⟩
      have ht := congrFun h t
      change (if W j t then (1 : ℝ) else -1) = 1 * (if W i t then 1 else -1) at ht
      cases hj : W j t <;> cases hi : W i t <;> norm_num [hj, hi] at ht <;> norm_num [hj, hi]
    · refine ⟨true, fun t => ?_⟩
      have ht := congrFun h t
      change (if W j t then (1 : ℝ) else -1) = -1 * (if W i t then 1 else -1) at ht
      cases hj : W j t <;> cases hi : W i t <;> norm_num [hj, hi] at ht <;> norm_num [hj, hi]
  · exact ⟨false, fun t => False.elim (hn ⟨t⟩)⟩

theorem maximal_roots_pairless {m n : ℕ} (r : CopyPartition m)
    (W : Fin m → Fin n → Bool) (hmax : RowCopyMaximal r W) :
    NoProportionalRows (signMatrixRect (fun i : CopyRoot r => W i)) := by
  intro i j hij a hcopy
  have hcopy' : signMatrixRect W i = a • signMatrixRect W j := hcopy
  obtain ⟨s, hs⟩ := proportional_sign_rows_are_copies_general W j i a hcopy'
  have he := hmax j i s hs
  rw [copyRoot_parent, copyRoot_parent] at he
  exact hij (Subtype.ext he.symm)

theorem maximal_copyCore_pairless {m n : ℕ} (r : CopyPartition m) (c : CopyPartition n)
    (W : Fin m → Fin n → Bool) (hW : MaximalCopyStructure r c W) :
    NoProportionalRows (signMatrixRect (copyCore r c W)) ∧
      NoProportionalCols (signMatrixRect (copyCore r c W)) := by
  constructor
  · exact noProportionalRows_col_retract (signMatrixRect (fun i : CopyRoot r => W i))
      Subtype.val (copyRootIndex c) (fun j => copySign (copyOrientation c j))
      (fun j => signMatrix_rows_proportional_of_xor (fun j (i : CopyRoot r) => W i j)
        (copyOrientation c j) (copyParent c j) j (fun i => hW.1.2 i j))
      (maximal_roots_pairless r W hW.2.1)
  · exact noProportionalRows_col_retract (signMatrixRect (fun j : CopyRoot c => fun i => W i j))
      Subtype.val (copyRootIndex r) (fun i => copySign (copyOrientation r i))
      (fun i => signMatrix_rows_proportional_of_xor (fun i (j : CopyRoot c) => W i j)
        (copyOrientation r i) (copyParent r i) i (fun j => hW.1.1 j i))
      (maximal_roots_pairless c (fun j i => W i j) hW.2.2)

end
end NearFair.General
