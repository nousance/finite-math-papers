module

public import Review.ExpansionProof.PartitionDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Partition

open Module Finset Function Core
open scoped Classical

variable {m k : ℕ} {P : Fin m → Fin m} {b : Fin m → Bool}

/-! # Counting canonical representatives

The greatest label either joins one of the existing blocks or starts a
singleton. Restriction to all preceding labels is canonical because their
representatives are at most the labels themselves.
-/

namespace Last

def append (P : Fin m → Fin m) (a : Fin (m+1)) : Fin (m+1) → Fin (m+1) :=
  Fin.snoc (α := fun _ => Fin (m+1)) (Fin.castSucc ∘ P) a

@[simp] theorem append_cast (a : Fin (m+1)) (i : Fin m) :
    append P a i.castSucc = (P i).castSucc := Fin.snoc_castSucc _ _ _

@[simp] theorem append_last (a : Fin (m+1)) : append P a (Fin.last m) = a :=
  Fin.snoc_last _ _

theorem append_image (a : Fin (m+1)) :
    univ.image (append P a) = insert a ((univ.image P).image Fin.castSucc) := by
  ext i
  simp only [image_image, mem_image, mem_univ, true_and, Fin.exists_fin_succ',
    append_last, append_cast, mem_insert, comp_apply]
  rw [or_comm, eq_comm (a := a)]

theorem singleton :
    append P (Fin.last m) ∈ partitions (m+1) (k+1) ↔ P ∈ partitions m k := by
  have hn : Fin.last m ∉ (univ.image P).image Fin.castSucc := by
    intro h
    obtain ⟨i, -, hi⟩ := mem_image.mp h
    exact Fin.castSucc_ne_last i hi
  simp only [mem_partitions, Fin.forall_fin_succ', append_cast, append_last,
    Fin.castSucc_le_castSucc_iff, Fin.castSucc_inj, le_refl, and_true,
    append_image, card_insert_of_notMem hn, card_image_of_injective _ (Fin.castSucc_injective m),
    Nat.add_right_cancel_iff]

theorem existing (i : Fin m) :
    append P i.castSucc ∈ partitions (m+1) k ↔ P ∈ partitions m k ∧ i ∈ univ.image P := by
  rw [mem_partitions, append_image]
  simp only [Fin.forall_fin_succ', append_cast, append_last, Fin.castSucc_le_castSucc_iff,
    Fin.castSucc_inj, Fin.le_last, and_true]
  constructor
  · rintro ⟨hle, ⟨he, hi⟩, hc⟩
    have hm : i ∈ univ.image P := mem_image.mpr ⟨i, mem_univ _, hi⟩
    rw [card_insert_of_mem (mem_image_of_mem Fin.castSucc hm),
      card_image_of_injective _ (Fin.castSucc_injective m)] at hc
    exact ⟨mem_partitions.mpr ⟨hle, he, hc⟩, hm⟩
  · rintro ⟨hP, hi⟩
    obtain ⟨hle, he, hc⟩ := mem_partitions.mp hP
    rw [card_insert_of_mem (mem_image_of_mem Fin.castSucc hi),
      card_image_of_injective _ (Fin.castSucc_injective m)]
    exact ⟨hle, ⟨he, fixed hP hi⟩, hc⟩

theorem decompose {Q : Fin (m+1) → Fin (m+1)} (hQ : Q ∈ partitions (m+1) k) :
    ∃ (P : Fin m → Fin m) (a : Fin (m+1)), append P a = Q := by
  have hl (i : Fin m) : (Q i.castSucc).val < m :=
    lt_of_le_of_lt (Fin.val_le_of_le ((mem_partitions.mp hQ).1 i.castSucc)) i.isLt
  refine ⟨fun i => (Q i.castSucc).castLT (hl i), Q (Fin.last m), ?_⟩
  funext i
  cases i using Fin.lastCases with
  | last => rw [append_last]
  | cast i => rw [append_cast, Fin.castSucc_castLT]

theorem recover {Q : Fin m → Fin m} {a c : Fin (m+1)}
    (h : append P a = append Q c) : P = Q ∧ a = c := by
  refine ⟨funext fun i => ?_, ?_⟩
  · simpa using congrFun h i.castSucc
  · simpa using congrFun h (Fin.last m)

def joinBlock (s : Σ _ : Fin m → Fin m, Fin m) := append s.1 s.2.castSucc

def newBlock (P : Fin m → Fin m) := append P (Fin.last m)

theorem split :
    partitions (m+1) (k+1) =
      ((partitions m (k+1)).sigma (fun P => univ.image P)).image joinBlock ∪
      (partitions m k).image newBlock := by
  ext Q
  rw [mem_union]
  constructor
  · intro hQ
    obtain ⟨P, a, rfl⟩ := decompose hQ
    cases a using Fin.lastCases with
    | last => exact Or.inr (mem_image.mpr ⟨P, singleton.mp hQ, rfl⟩)
    | cast i => exact Or.inl (mem_image.mpr ⟨⟨P, i⟩, mem_sigma.mpr ((existing i).mp hQ), rfl⟩)
  · rintro (h|h)
    · obtain ⟨⟨P, i⟩, hp, rfl⟩ := mem_image.mp h
      exact (existing i).mpr (mem_sigma.mp hp)
    · obtain ⟨P, hp, rfl⟩ := mem_image.mp h
      exact singleton.mpr hp

theorem recurrence (m k : ℕ) :
    (partitions (m+1) (k+1)).card =
      (k+1) * (partitions m (k+1)).card + (partitions m k).card := by
  have hd : Disjoint (((partitions m (k+1)).sigma (fun P => univ.image P)).image joinBlock)
      ((partitions m k).image newBlock) := by
    rw [disjoint_left]
    intro Q h₁ h₂
    obtain ⟨⟨P, i⟩, -, rfl⟩ := mem_image.mp h₁
    obtain ⟨R, -, he⟩ := mem_image.mp h₂
    exact Fin.castSucc_ne_last i (recover he.symm).2
  have hj : Injective (joinBlock (m := m)) := by
    rintro ⟨P, i⟩ ⟨Q, j⟩ h
    obtain ⟨rfl, e⟩ := recover h
    have : i = j := Fin.castSucc_inj.mp e
    subst j
    rfl
  have hn : Injective (newBlock (m := m)) := fun _ _ h => (recover h).1
  rw [split, card_union_of_disjoint hd, card_image_of_injective _ hj,
    card_image_of_injective _ hn, card_sigma,
    sum_const_nat (m := k+1) (fun P hP => (mem_partitions.mp hP).2.2), mul_comm]

end Last

/-- Least-representative maps count ordinary set partitions, including
the empty partition and all impossible indices. -/
theorem card_partitions : ∀ m k : ℕ, (partitions m k).card = Nat.stirlingSecond m k
  | 0, 0 => by simp [partitions]
  | 0, k+1 => by simp [partitions]
  | m+1, 0 => by simp [partitions]
  | m+1, k+1 => by
    rw [Last.recurrence, card_partitions m (k+1), card_partitions m k,
      Nat.stirlingSecond_succ_succ]

end FiniteMath.Boundary.Expansion.Partition
end
