module

public import Review.ExpansionProof.GainSplits
public import Review.ExpansionProof.DirectionReverse

@[expose] public section

/-! # Counting normalized marked words before simultaneous reversal -/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Finset Expansion
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k)

def marks : Finset (Fin m × Fin k) :=
  univ.filter fun p => p.2 = C.block p.1 ∨ C.size (C.block p.1) = 2

def markedSplits : Finset ((_: Fin m × Fin k) × Finset (Fin m)) :=
  C.marks.sigma fun p => splits ((C.labels p.2).erase p.1)

theorem mem_markedSplits {i : Fin m} {b : Fin k} {s : Finset (Fin m)} :
    ⟨(i, b), s⟩ ∈ C.markedSplits ↔
      (b = C.block i ∨ C.size (C.block i) = 2) ∧ s ∈ splits ((C.labels b).erase i) := by
  simp [markedSplits, marks]

theorem card_markedSplits :
    C.markedSplits.card = ((univ.filter C.nonbinary).filter C.maximalDirection).card := by
  refine card_bij (fun p _ => markedWord p.1.1 p.2) ?_ ?_ ?_
  · rintro ⟨⟨i, b⟩, s⟩ hp
    obtain ⟨hb, hs⟩ := C.mem_markedSplits.mp hp
    obtain ⟨ha, h⟩ := C.marked_of_split hb hs
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ha⟩, i, b, h⟩
  · rintro ⟨⟨i, b⟩, s⟩ hp ⟨⟨j, c⟩, u⟩ hq he
    change markedWord i s = markedWord j u at he
    obtain ⟨hb, hs⟩ := C.mem_markedSplits.mp hp
    obtain ⟨hc, hu⟩ := C.mem_markedSplits.mp hq
    have hi : i = j := uniqueOne.eq (markedWord_one i s) (he.symm ▸ markedWord_one j u)
    subst j
    have hs' := C.split_excludes_label hs
    have hu' := C.split_excludes_label hu
    have he' : s = u := by
      ext l
      rw [← markedWord_two hs', ← markedWord_two hu', he]
    subst u
    obtain ⟨r, hr⟩ := (mem_splits.mp hs).2.1
    have hb' := C.mem_labels.mp (mem_erase.mp ((mem_splits.mp hs).1 hr)).2
    have hc' := C.mem_labels.mp (mem_erase.mp ((mem_splits.mp hu).1 hr)).2
    have : b = c := hb'.symm.trans hc'
    rw [this]
  · intro a ha
    obtain ⟨ha, i, b, h⟩ := mem_filter.mp ha
    have hn := (mem_filter.mp ha).2
    exact ⟨⟨(i, b), _⟩, C.mem_markedSplits.mpr ⟨h.2.2, C.split_of_marked hn h⟩,
      markedWord_eq h.1⟩

theorem twice_card_maximal :
    2 * (C.extra.filter fun V => gain V = 2).card = C.markedSplits.card := by
  rw [C.card_extra_filter, C.card_markedSplits]
  exact congrArg Finset.card (filter_congr fun a ha => C.direction_gain_eq_two_iff (mem_filter.mp ha).2)

/-- The number of choices on the second block b when the middle digit
is in block j. This count still includes both orientations. -/
def splitCount (j b : Fin k) : ℕ :=
  if b = j then 2 ^ (C.size b - 1) - 2 else if C.size j = 2 then 2 ^ C.size b - 2 else 0

theorem count_by_label :
    C.markedSplits.card = ∑ i : Fin m, ∑ b, C.splitCount (C.block i) b := by
  rw [markedSplits, card_sigma, marks, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  by_cases hb : b = C.block i
  · subst b
    simp [splitCount, card_splits, card_erase_of_mem ((C.mem_labels (i := i)).mpr rfl)]
  · have hi : i ∉ C.labels b := fun h => hb (C.mem_labels.mp h).symm
    simp [splitCount, hb, card_splits, erase_eq_of_notMem hi]

theorem count_by_block :
    C.markedSplits.card = ∑ j : Fin k, C.size j * ∑ b, C.splitCount j b := by
  rw [C.count_by_label, ← sum_fiberwise univ C.block]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl (fun i hi => congrArg (fun d => ∑ b, C.splitCount d b)
      (mem_filter.mp hi).2), sum_const, smul_eq_mul]
  exact congrArg (fun x => x * ∑ b, C.splitCount j b) (C.card_labels j)

end FiniteMath.Boundary.Core.SignedCopy
end
