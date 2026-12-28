module

public import Review.ExpansionProof.PartitionDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Partition

open Module Finset Function Core
open scoped Classical

variable {m k : ℕ} {P : Fin m → Fin m} {b : Fin m → Bool}

/-! # Unique presentation of a signed copy space

Space membership determines all coordinate equalities up to sign.
Choosing the least representative of each block and orienting it
positively removes both kinds of ambiguity.
-/

theorem space_eq_iff (C : SignedCopy m k) (hP : P ∈ partitions m k) (hb : b ∈ orientations P) :
    C.space = (copies hP hb).space ↔
      ∀ i, C.block (P i) = C.block i ∧ sign (C.orient i) = sign (b i) * sign (C.orient (P i)) := by
  constructor
  · intro he i
    have ht (x : Fin k → ℝ) : sign (C.orient i) * x (C.block i) =
        sign (b i) * (sign (C.orient (P i)) * x (C.block (P i))) :=
      (mem_space hP hb).mp (he ▸ (show C.lift x ∈ C.space from ⟨_, rfl⟩)) i
    constructor
    · by_contra hn
      have hx := ht (Pi.single (C.block i) 1)
      simp [hn] at hx
    · simpa using ht 1
  · intro h
    apply Submodule.eq_of_le_of_finrank_le _ (by rw [SignedCopy.dim, SignedCopy.dim])
    rintro _ ⟨x, rfl⟩
    apply (mem_space hP hb).mpr
    intro i
    rw [SignedCopy.lift_apply, SignedCopy.lift_apply, (h i).1, (h i).2, mul_assoc]

variable {Q : Fin m → Fin m} {c : Fin m → Bool}

theorem rep_le (hP : P ∈ partitions m k) (hb : b ∈ orientations P)
    (hQ : Q ∈ partitions m k) (hc : c ∈ orientations Q)
    (he : (copies hP hb).space = (copies hQ hc).space) (i : Fin m) : P i ≤ Q i := by
  have h := ((space_eq_iff _ hQ hc).mp he i).1
  rw [← rep_block hP hb i, ← h, rep_block]
  exact (mem_partitions.mp hP).1 _

theorem copies_injective (hP : P ∈ partitions m k) (hb : b ∈ orientations P)
    (hQ : Q ∈ partitions m k) (hc : c ∈ orientations Q)
    (he : (copies hP hb).space = (copies hQ hc).space) : P = Q ∧ b = c := by
  have hpq : P = Q := funext fun i =>
    le_antisymm (rep_le hP hb hQ hc he i) (rep_le hQ hc hP hb he.symm i)
  refine ⟨hpq, ?_⟩
  funext i
  apply FiniteMath.Review.ExpansionGeometry.sign_injective
  have h := ((space_eq_iff _ hQ hc).mp he i).2
  rw [orient, ← hpq, mem_orientations.mp hb i, show sign true = (1 : ℝ) from rfl, mul_one] at h
  exact h

variable (C : SignedCopy m k)

def blockOf (i : Fin m) : Finset (Fin m) := univ.filter fun j => C.block j = C.block i

theorem mem_blockOf (i j : Fin m) : j ∈ blockOf C i ↔ C.block j = C.block i := by simp [blockOf]

def least (i : Fin m) : Fin m := (blockOf C i).min' ⟨i, (mem_blockOf C i i).mpr rfl⟩

theorem least_le (i : Fin m) : least C i ≤ i :=
  min'_le _ _ ((mem_blockOf C i i).mpr rfl)

theorem block_least (i : Fin m) : C.block (least C i) = C.block i :=
  (mem_blockOf C i _).mp (min'_mem _ _)

theorem least_of_block {i j : Fin m} (h : C.block i = C.block j) :
    least C i = least C j := by
  have he : blockOf C i = blockOf C j := by simp [blockOf, h]
  unfold least
  congr 1

theorem least_mem : least C ∈ partitions m k := by
  refine mem_partitions.mpr ⟨least_le C, fun i => least_of_block C (block_least C i), ?_⟩
  have he : (univ.image (least C)).image C.block = univ := by
    rw [eq_univ_iff_forall]
    intro j
    exact mem_image.mpr ⟨_, mem_image_of_mem (least C) (mem_univ (C.rep j)),
      (block_least C _).trans (C.block_rep j)⟩
  have hi : Set.InjOn C.block (↑(univ.image (least C))) := by
    intro i hi j hj h
    obtain ⟨i, -, rfl⟩ := mem_image.mp hi
    obtain ⟨j, -, rfl⟩ := mem_image.mp hj
    rw [block_least, block_least] at h
    exact least_of_block C h
  rw [← card_image_iff.mpr hi, he, card_univ, Fintype.card_fin]

def relative (i : Fin m) : Bool := C.orient i == C.orient (least C i)

theorem relative_mem : relative C ∈ orientations (least C) := by
  rw [mem_orientations]
  intro i
  simp [relative, (mem_partitions.mp (least_mem C)).2.1]

theorem canonical : (copies (least_mem C) (relative_mem C)).space = C.space := by
  symm
  rw [space_eq_iff]
  intro i
  refine ⟨block_least C i, ?_⟩
  unfold relative
  cases C.orient i <;> cases C.orient (least C i) <;>
    norm_num [sign, FiniteMath.Review.ExpansionGeometry.sign]

end FiniteMath.Boundary.Expansion.Partition
end
