module

public import Review.ExpansionProof.CoreIncidence
public import Mathlib.Combinatorics.Enumerative.Stirling

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Partition

open Module Finset Function Core
open scoped Classical

variable {m k : ℕ} {P : Fin m → Fin m} {b : Fin m → Bool}

/-! # Canonical labelled copy partitions

A partition is represented by the map to the least label of each block.
We enumerate the representatives in increasing order. Orientations record
each sign relative to its block's representative.
-/

def partitions (m k : ℕ) : Finset (Fin m → Fin m) :=
  univ.filter fun P => (∀ i, P i ≤ i) ∧ (∀ i, P (P i) = P i) ∧ (univ.image P).card = k

theorem mem_partitions :
    P ∈ partitions m k ↔ (∀ i, P i ≤ i) ∧ (∀ i, P (P i) = P i) ∧ (univ.image P).card = k := by
  simp only [partitions, mem_filter, mem_univ, true_and]

def orientations (P : Fin m → Fin m) : Finset (Fin m → Bool) :=
  univ.filter fun b => ∀ i, b (P i) = true

theorem mem_orientations : b ∈ orientations P ↔ ∀ i, b (P i) = true := by
  simp only [orientations, mem_filter, mem_univ, true_and]

theorem fixed (hP : P ∈ partitions m k) {i : Fin m} (hi : i ∈ univ.image P) : P i = i := by
  obtain ⟨j, -, rfl⟩ := mem_image.mp hi
  exact (mem_partitions.mp hP).2.1 j

theorem positive (hb : b ∈ orientations P) {i : Fin m} (hi : i ∈ univ.image P) :
    b i = true := by
  obtain ⟨j, -, rfl⟩ := mem_image.mp hi
  exact mem_orientations.mp hb j

theorem card_orientations (hP : P ∈ partitions m k) : (orientations P).card = 2 ^ (m - k) := by
  let T := (univ.image P)ᶜ
  have he : (orientations P).card = (univ : Finset (↥T → Bool)).card := by
    refine card_bij (fun b _ (i : T) => b i.val) (fun _ _ => mem_univ _) ?_ ?_
    · intro x hx y hy h
      funext i
      by_cases hi : i ∈ univ.image P
      · rw [positive hx hi, positive hy hi]
      · exact congrFun h ⟨i, mem_compl.mpr hi⟩
    · intro x _
      refine ⟨fun i => if hi : i ∈ T then x ⟨i, hi⟩ else true, ?_, ?_⟩
      · apply mem_orientations.mpr
        intro i
        have hi : P i ∉ T := fun h => mem_compl.mp h (mem_image_of_mem P (mem_univ i))
        simp only [dite_eq_right hi]
      · funext i
        simp [i.property]
  rw [he, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_compl,
    Fintype.card_fin, (mem_partitions.mp hP).2.2]

def reps (hP : P ∈ partitions m k) : Fin k ≃o ↥(univ.image P) :=
  (univ.image P).orderIsoOfFin (mem_partitions.mp hP).2.2

def index (hP : P ∈ partitions m k) (i : Fin m) : Fin k :=
  (reps hP).symm ⟨P i, mem_image_of_mem P (mem_univ i)⟩

theorem reps_index (hP : P ∈ partitions m k) (i : Fin m) :
    (reps hP (index hP i)).val = P i := by simp [index]

theorem index_reps (hP : P ∈ partitions m k) (j : Fin k) :
    index hP (reps hP j).val = j := by
  apply (reps hP).injective
  exact Subtype.ext ((reps_index hP _).trans (fixed hP (reps hP j).property))

def copies (hP : P ∈ partitions m k) (hb : b ∈ orientations P) : SignedCopy m k where
  block := index hP
  rep j := (reps hP j).val
  orient := b
  block_rep := index_reps hP
  orient_rep j := positive hb (reps hP j).property

theorem rep_block (hP : P ∈ partitions m k) (hb : b ∈ orientations P) (i : Fin m) :
    (copies hP hb).rep ((copies hP hb).block i) = P i := reps_index hP i

theorem orient (hP : P ∈ partitions m k) (hb : b ∈ orientations P) :
    (copies hP hb).orient = b := rfl

theorem mem_space (hP : P ∈ partitions m k) (hb : b ∈ orientations P) {x : Fin m → ℝ} :
    x ∈ (copies hP hb).space ↔ ∀ i, x i = sign (b i) * x (P i) := by
  simp only [SignedCopy.mem_iff, rep_block, orient]

end FiniteMath.Boundary.Expansion.Partition
end
