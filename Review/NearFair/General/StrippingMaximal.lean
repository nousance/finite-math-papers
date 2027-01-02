module
public import Review.NearFair.General.StrippingDeterministic
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
open scoped Classical
noncomputable section

def CopyRelated {ι κ : Type*} (W : ι → κ → Bool) (i j : ι) : Prop :=
  ∃ s, SignedCopy W i j s

theorem copyRelated_refl {ι κ : Type*} (W : ι → κ → Bool) (i : ι) : CopyRelated W i i :=
  ⟨false, fun _ => by simp⟩

theorem copyRelated_symm {ι κ : Type*} {W : ι → κ → Bool} {i j : ι}
    (h : CopyRelated W i j) : CopyRelated W j i := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, signedCopy_symm W i j s hs⟩

theorem copyRelated_trans {ι κ : Type*} {W : ι → κ → Bool} {i j k : ι}
    (hij : CopyRelated W i j) (hjk : CopyRelated W j k) : CopyRelated W i k := by
  obtain ⟨s, hs⟩ := hij
  obtain ⟨t, ht⟩ := hjk
  refine ⟨xor t s, fun l => ?_⟩
  rw [ht l, hs l, Bool.xor_assoc]

def copyClass {m n : ℕ} (W : Fin m → Fin n → Bool) (i : Fin m) : Finset (Fin m) :=
  univ.filter (CopyRelated W i)

@[simp] theorem mem_copyClass {m n : ℕ} (W : Fin m → Fin n → Bool) (i j : Fin m) :
    j ∈ copyClass W i ↔ CopyRelated W i j := by simp [copyClass]

theorem copyClass_nonempty {m n : ℕ} (W : Fin m → Fin n → Bool) (i : Fin m) :
    (copyClass W i).Nonempty := ⟨i, (mem_copyClass W i i).mpr (copyRelated_refl W i)⟩

theorem copyClass_eq_of_related {m n : ℕ} (W : Fin m → Fin n → Bool) {i j : Fin m}
    (hij : CopyRelated W i j) : copyClass W i = copyClass W j := by
  ext k
  simp only [mem_copyClass]
  exact ⟨fun hik => copyRelated_trans (copyRelated_symm hij) hik,
    fun hjk => copyRelated_trans hij hjk⟩

def canonicalCopyParent {m n : ℕ} (W : Fin m → Fin n → Bool) (i : Fin m) : Fin m :=
  (copyClass W i).min' (copyClass_nonempty W i)

theorem canonicalCopyParent_related {m n : ℕ} (W : Fin m → Fin n → Bool) (i : Fin m) :
    CopyRelated W i (canonicalCopyParent W i) :=
  (mem_copyClass W i _).mp (min'_mem _ _)

theorem canonicalCopyParent_eq_of_related {m n : ℕ} (W : Fin m → Fin n → Bool)
    {i j : Fin m} (h : CopyRelated W i j) : canonicalCopyParent W i = canonicalCopyParent W j := by
  have he := copyClass_eq_of_related W h
  unfold canonicalCopyParent
  simp only [he]

theorem canonicalCopyParent_idempotent {m n : ℕ} (W : Fin m → Fin n → Bool) (i : Fin m) :
    canonicalCopyParent W (canonicalCopyParent W i) = canonicalCopyParent W i :=
  (canonicalCopyParent_eq_of_related W (canonicalCopyParent_related W i)).symm

theorem canonicalCopyParent_le {m n : ℕ} (W : Fin m → Fin n → Bool) (i : Fin m) :
    canonicalCopyParent W i ≤ i :=
  min'_le _ _ ((mem_copyClass W i i).mpr (copyRelated_refl W i))

def canonicalCopyOrientation {m n : ℕ} (W : Fin m → Fin n → Bool) (i : Fin m) : Bool :=
  if canonicalCopyParent W i = i then false
  else Classical.choose (copyRelated_symm (canonicalCopyParent_related W i))

theorem canonicalCopyOrientation_copies {m n : ℕ} (W : Fin m → Fin n → Bool) (i : Fin m) :
    SignedCopy W (canonicalCopyParent W i) i (canonicalCopyOrientation W i) := by
  by_cases hi : canonicalCopyParent W i = i
  · simp only [canonicalCopyOrientation, hi, ite_true]
    intro j
    simp
  · simpa only [canonicalCopyOrientation, ite_eq_right hi] using
      Classical.choose_spec (copyRelated_symm (canonicalCopyParent_related W i))

def canonicalRowPartition {m n : ℕ} (W : Fin m → Fin n → Bool) : CopyPartition m :=
  ⟨(canonicalCopyParent W, canonicalCopyOrientation W), canonicalCopyParent_idempotent W,
    canonicalCopyParent_le W, fun i hi => by
      change canonicalCopyParent W i = i at hi
      change canonicalCopyOrientation W i = false
      simp only [canonicalCopyOrientation, hi, ite_true]⟩

theorem canonicalRowPartition_event {m n : ℕ} (W : Fin m → Fin n → Bool) :
    columnEvent (copyPartitionPattern (canonicalRowPartition W)) W := by
  intro j i
  exact canonicalCopyOrientation_copies W i j

theorem canonicalRowPartition_maximal {m n : ℕ} (W : Fin m → Fin n → Bool) :
    RowCopyMaximal (canonicalRowPartition W) W := by
  intro i j s hs
  exact canonicalCopyParent_eq_of_related W ⟨s, hs⟩

theorem canonical_maximal_structure {m n : ℕ} (W : Fin m → Fin n → Bool) :
    MaximalCopyStructure (canonicalRowPartition W) (canonicalRowPartition (fun j i => W i j)) W :=
  ⟨⟨canonicalRowPartition_event W, canonicalRowPartition_event (fun j i => W i j)⟩,
    canonicalRowPartition_maximal W, canonicalRowPartition_maximal (fun j i => W i j)⟩

theorem exists_maximal_copy_structure {m n : ℕ} (W : Fin m → Fin n → Bool) :
    ∃ r : CopyPartition m, ∃ c : CopyPartition n, MaximalCopyStructure r c W :=
  ⟨canonicalRowPartition W, canonicalRowPartition (fun j i => W i j), canonical_maximal_structure W⟩

end
end NearFair.General
