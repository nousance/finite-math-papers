module

public import Review.ExpansionProof.BiasDefs
public import Review.ExpansionProof.DirectionSpaces

@[expose] public section

/-!
# The positions which may vanish in a nonbinary direction

Normalize each oriented block to have minimum digit 0. A digit 1 must
occur in the block containing the zero of a one-zero realization. Either
the zero is itself the only digit 1, or its block consists of this one
digit 0 and all the digits 1. These two alternatives can both occur,
on different labels, when the width-one block has size two.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Finset Expansion
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k) {a : Word m} {i : Fin m}

def varying (a : Word m) : Finset (Fin k) :=
  univ.filter fun b => ∃ j, C.block j = b ∧ a j ≠ 0

def freeBlocks (a : Word m) : Finset (Fin k) := (C.varying a)ᶜ

@[simp] theorem mem_varying {b : Fin k} :
    b ∈ C.varying a ↔ ∃ j, C.block j = b ∧ a j ≠ 0 := by simp [varying]

theorem mem_freeBlocks {b : Fin k} :
    b ∈ C.freeBlocks a ↔ ∀ j, C.block j = b → a j = 0 := by
  simp [freeBlocks]

theorem block_counts (a : Word m) : (C.freeBlocks a).card + (C.varying a).card = k := by
  rw [add_comm, freeBlocks, card_add_card_compl, Fintype.card_fin]

theorem varying_of_ne (hi : a i ≠ 0) : C.block i ∈ C.varying a :=
  C.mem_varying.mpr ⟨i, rfl, hi⟩

theorem active_of_varying (ha : C.normalized a) (hi : C.block i ∈ C.varying a) :
    i ∈ active C.space := by
  apply C.active_copy_iff.mpr
  obtain ⟨j, hj, hz⟩ := ha (C.block i)
  obtain ⟨l, hl, hn⟩ := C.mem_varying.mp hi
  by_cases h : j = i
  · exact ⟨l, hl, fun e => hn ((congrArg a (e.trans h.symm)).trans hz)⟩
  · exact ⟨j, hj, h⟩

def uniqueOne (a : Word m) (i : Fin m) : Prop := ∀ j, a j = 1 ↔ j = i

def singleLow (a : Word m) (i : Fin m) : Prop :=
  a i = 0 ∧ ∀ j, a j = 1 ↔ C.block j = C.block i ∧ j ≠ i

def eligible (a : Word m) : Finset (Fin m) :=
  univ.filter fun i => uniqueOne a i ∨ C.singleLow a i

@[simp] theorem mem_eligible :
    i ∈ C.eligible a ↔ uniqueOne a i ∨ C.singleLow a i := by simp [eligible]

theorem varying_of_eligible (ha : C.nonbinary a) (hi : i ∈ C.eligible a) :
    C.block i ∈ C.varying a := by
  rcases C.mem_eligible.mp hi with h | h
  · exact C.varying_of_ne (by rw [(h i).mpr rfl]; decide)
  · obtain ⟨j, hj⟩ := ha.2.1
    exact C.mem_varying.mpr ⟨j, ((h.2 j).mp hj).1, by rw [hj]; decide⟩

theorem eligible_subset (ha : C.nonbinary a) : C.eligible a ⊆ active C.space :=
  fun _ hi => C.active_of_varying ha.1 (C.varying_of_eligible ha hi)

/-- The mark i is the unique middle digit. The mark b is the block
containing both endpoints. If the marks lie in distinct blocks, i must
be in a pair. -/
def marked (a : Word m) (i : Fin m) (b : Fin k) : Prop :=
  uniqueOne a i ∧ (∀ j, a j = 2 → C.block j = b) ∧
  (b = C.block i ∨ C.size (C.block i) = 2)

def maximalDirection (a : Word m) : Prop := ∃ i b, C.marked a i b

end FiniteMath.Boundary.Core.SignedCopy
end
