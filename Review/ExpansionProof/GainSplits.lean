module

public import Review.ExpansionProof.Gain

@[expose] public section

/-!
# Coding a maximal direction by a nontrivial split

Choose the unique digit-1 label i and the block b containing the digits 2.
The labels with digit 2 form a nonempty proper subset of the labels of b
other than i. All other digits are zero.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Finset Expansion
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k) {a : Word m}
    {i j : Fin m} {b : Fin k} {s u : Finset (Fin m)}

def splits (s : Finset (Fin m)) : Finset (Finset (Fin m)) := (s.powerset.erase ∅).erase s

theorem mem_splits : u ∈ splits s ↔ u ⊆ s ∧ u.Nonempty ∧ ∃ j ∈ s, j ∉ u := by
  rw [splits, mem_erase, mem_erase, mem_powerset]
  constructor
  · rintro ⟨hne, hp, hs⟩
    refine ⟨hs, ne_empty_iff_nonempty.mp hp, ?_⟩
    by_contra! h
    exact hne (Subset.antisymm hs h)
  · rintro ⟨hu, hp, j, hj, hn⟩
    exact ⟨fun he => hn (he.symm ▸ hj), hp.ne_empty, hu⟩

theorem card_splits (s : Finset (Fin m)) : (splits s).card = 2 ^ s.card - 2 := by
  by_cases hs : s = ∅
  · simp [splits, hs]
  unfold splits
  rw [card_erase_of_mem (mem_erase.mpr ⟨hs, mem_powerset.mpr (Subset.refl s)⟩),
    card_erase_of_mem (mem_powerset.mpr (empty_subset _)), card_powerset]
  omega

def markedWord (i : Fin m) (s : Finset (Fin m)) : Word m :=
  fun j => if j = i then 1 else if j ∈ s then 2 else 0

theorem markedWord_one (i : Fin m) (s : Finset (Fin m)) : uniqueOne (markedWord i s) i := by
  intro j
  by_cases h : j = i <;> by_cases g : j ∈ s <;> simp [markedWord, h, g]

theorem markedWord_two (hi : i ∉ s) : markedWord i s j = 2 ↔ j ∈ s := by
  by_cases h : j = i
  · simp [markedWord, h, hi]
  · by_cases g : j ∈ s <;> simp [markedWord, h, g]

theorem markedWord_eq (h : uniqueOne a i) :
    markedWord i (univ.filter fun j => a j = 2) = a := by
  funext j
  unfold markedWord
  simp only [mem_filter, mem_univ, true_and, ← h j]
  generalize a j = z
  fin_cases z <;> rfl

theorem split_excludes_label (hs : s ∈ splits ((C.labels b).erase i)) : i ∉ s :=
  fun hi => (mem_erase.mp ((mem_splits.mp hs).1 hi)).1 rfl

theorem marked_of_split (hb : b = C.block i ∨ C.size (C.block i) = 2)
    (hs : s ∈ splits ((C.labels b).erase i)) :
    C.nonbinary (markedWord i s) ∧ C.marked (markedWord i s) i b := by
  have hi := C.split_excludes_label hs
  obtain ⟨hu, ⟨r, hr⟩, j, hj, hj'⟩ := mem_splits.mp hs
  have h₂ (l) (hl : l ∈ s) : C.block l = b := C.mem_labels.mp (mem_erase.mp (hu hl)).2
  refine ⟨⟨?_, ⟨i, (markedWord_one i s i).mpr rfl⟩, ⟨r, (markedWord_two hi).mpr hr⟩⟩,
    markedWord_one i s, fun l hl => h₂ l ((markedWord_two hi).mp hl), hb⟩
  intro d
  by_cases hd : d = b
  · exact ⟨j, (C.mem_labels.mp (mem_erase.mp hj).2).trans hd.symm,
      by simp [markedWord, (mem_erase.mp hj).1, hj']⟩
  have hpos : 0 < ((C.labels d).erase i).card := by
    by_cases he : d = C.block i
    · have hsize := hb.resolve_left (fun h => hd (he.trans h.symm))
      rw [he, card_erase_of_mem (C.mem_labels.mpr rfl), C.card_labels, hsize]
      decide
    · rw [erase_eq_of_notMem (fun h => he (C.mem_labels.mp h).symm)]
      exact card_pos.mpr ⟨C.rep d, C.mem_labels.mpr (C.block_rep d)⟩
  obtain ⟨l, hl⟩ := card_pos.mp hpos
  obtain ⟨hn, hmem⟩ := mem_erase.mp hl
  have he := C.mem_labels.mp hmem
  have hnot : l ∉ s := fun h => hd (he.symm.trans (h₂ l h))
  exact ⟨l, he, by simp [markedWord, hn, hnot]⟩

theorem split_of_marked (ha : C.nonbinary a) (h : C.marked a i b) :
    (univ.filter fun j => a j = 2) ∈ splits ((C.labels b).erase i) := by
  obtain ⟨j, hj, hz⟩ := ha.1 b
  obtain ⟨r, hr⟩ := ha.2.2
  have h₁ := (h.1 i).mpr rfl
  refine mem_splits.mpr ⟨?_, ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩, j, ?_, ?_⟩
  · intro l hl
    have hl' := (mem_filter.mp hl).2
    exact mem_erase.mpr ⟨fun he => by simp [he, h₁] at hl', C.mem_labels.mpr (h.2.1 l hl')⟩
  · exact mem_erase.mpr ⟨fun he => by simp [he, h₁] at hz, C.mem_labels.mpr hj⟩
  · simp [hz]

end FiniteMath.Boundary.Core.SignedCopy
end
