module

public import Review.ExpansionProof.GainCard

@[expose] public section

/-! # At most two eligible labels -/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Finset Expansion
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k) {a : Word m} {i j : Fin m} {b : Fin k}

def labels (b : Fin k) : Finset (Fin m) := univ.filter fun i => C.block i = b

@[simp] theorem mem_labels : i ∈ C.labels b ↔ C.block i = b := by simp [labels]

@[simp] theorem card_labels (b : Fin k) : (C.labels b).card = C.size b := by
  unfold size Block
  rw [Fintype.card_subtype]
  rfl

theorem uniqueOne.eq (hi : uniqueOne a i) (hj : uniqueOne a j) : i = j :=
  (hj i).mp ((hi i).mpr rfl)

theorem singleLow_eq (ha : C.nonbinary a) (hi : C.singleLow a i) (hj : C.singleLow a j) :
    i = j := by
  obtain ⟨r, hr⟩ := ha.2.1
  have he := ((hi.2 r).mp hr).1.symm.trans ((hj.2 r).mp hr).1
  by_contra hn
  have h₁ := (hj.2 i).mpr ⟨he, hn⟩
  simp [hi.1] at h₁

theorem eligible_card_le (ha : C.nonbinary a) : (C.eligible a).card ≤ 2 := by
  obtain ⟨p, hp⟩ := ha.2.1
  by_cases h : ∃ r, C.singleLow a r
  · obtain ⟨r, hr⟩ := h
    refine le_trans (card_le_card (t := {p, r}) ?_) card_le_two
    intro i hi
    rcases C.mem_eligible.mp hi with h | h
    · exact mem_insert.mpr (Or.inl ((h p).mp hp).symm)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (C.singleLow_eq ha h hr)))
  · apply le_trans _ (by decide : 1 ≤ 2)
    apply card_le_one.mpr
    intro i hi j hj
    exact uniqueOne.eq ((C.mem_eligible.mp hi).resolve_right fun hi => h ⟨_, hi⟩)
      ((C.mem_eligible.mp hj).resolve_right fun hj => h ⟨_, hj⟩)

theorem two_eligible (ha : C.nonbinary a) (he : 1 < (C.eligible a).card) :
    ∃ i j, uniqueOne a i ∧ C.singleLow a j := by
  obtain ⟨i, hi, j, hj, hn⟩ := one_lt_card.mp he
  rcases C.mem_eligible.mp hi with h | h <;> rcases C.mem_eligible.mp hj with g | g
  · exact (hn (uniqueOne.eq h g)).elim
  · exact ⟨_, _, h, g⟩
  · exact ⟨_, _, g, h⟩
  · exact (hn (C.singleLow_eq ha h g)).elim

theorem singleLow_no_two (hi : C.singleLow a i) (hj : a j = 2) : C.block j ≠ C.block i := by
  intro h
  have hn : j ≠ i := by rintro rfl; simp [hi.1] at hj
  have he := (hi.2 j).mpr ⟨h, hn⟩
  simp [hj] at he

theorem one_low_size (hi : uniqueOne a i) (hj : C.singleLow a j) :
    C.size (C.block i) = 2 := by
  obtain ⟨h, hn⟩ := (hj.2 i).mp ((hi i).mpr rfl)
  have he : C.labels (C.block i) = {i, j} := by
    ext r
    rw [C.mem_labels, mem_insert, mem_singleton]
    constructor
    · intro hr
      by_cases g : r = j
      · exact Or.inr g
      · exact Or.inl ((hi r).mp ((hj.2 r).mpr ⟨hr.trans h, g⟩))
    · rintro (rfl | rfl)
      · rfl
      · exact h.symm
  rw [← C.card_labels, he, card_pair hn]

theorem low_of_size_two (ha : C.normalized a) (hi : uniqueOne a i)
    (hs : C.size (C.block i) = 2) : 1 < (C.eligible a).card := by
  obtain ⟨j, hj, hz⟩ := ha (C.block i)
  have hn : i ≠ j := by
    intro he
    have h := (hi i).mpr rfl
    rw [he, hz] at h
    contradiction
  have he : ({i, j} : Finset _) = C.labels (C.block i) := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (C.mem_labels.mpr rfl) (singleton_subset_iff.mpr (C.mem_labels.mpr hj))
    · rw [C.card_labels, hs, card_pair hn]
  refine one_lt_card.mpr ⟨i, C.mem_eligible.mpr (Or.inl hi), j,
    C.mem_eligible.mpr (Or.inr ⟨hz, ?_⟩), hn⟩
  intro r
  rw [hi, hj, ← C.mem_labels, ← he, mem_insert, mem_singleton]
  exact ⟨fun g => ⟨Or.inl g, g.symm ▸ hn⟩, fun h => h.1.resolve_right h.2⟩

theorem varying_pos (ha : C.nonbinary a) : 0 < (C.varying a).card := by
  obtain ⟨j, hj⟩ := ha.2.1
  exact card_pos.mpr ⟨C.block j, C.varying_of_ne (by rw [hj]; decide)⟩

theorem no_low_of_one_block (ha : C.nonbinary a) (hv : (C.varying a).card = 1) :
    ¬ C.singleLow a i := by
  intro h
  obtain ⟨j, hj⟩ := ha.2.2
  exact C.singleLow_no_two h hj (card_le_one.mp hv.le _ (C.varying_of_ne (by rw [hj]; decide))
    _ (C.varying_of_eligible ha (C.mem_eligible.mpr (Or.inr h))))

theorem marked_of_one_block (ha : C.nonbinary a) (hv : (C.varying a).card = 1)
    (hi : i ∈ C.eligible a) : C.marked a i (C.block i) := by
  refine ⟨(C.mem_eligible.mp hi).resolve_right (C.no_low_of_one_block ha hv),
    fun j hj => ?_, Or.inl rfl⟩
  exact card_le_one.mp hv.le _ (C.varying_of_ne (by rw [hj]; decide)) _
    (C.varying_of_eligible ha hi)

theorem maximal_of_two_blocks (ha : C.nonbinary a) (hv : (C.varying a).card = 2)
    (he : 1 < (C.eligible a).card) : C.maximalDirection a := by
  obtain ⟨i, j, hi, hj⟩ := C.two_eligible ha he
  obtain ⟨r, hr⟩ := ha.2.2
  have hne := C.singleLow_no_two hj hr
  have hset : ({C.block r, C.block j} : Finset _) = C.varying a := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (C.varying_of_ne (by rw [hr]; decide))
        (singleton_subset_iff.mpr (C.varying_of_eligible ha (C.mem_eligible.mpr (Or.inr hj))))
    · rw [card_pair hne, hv]
  refine ⟨i, C.block r, hi, fun l hl => ?_, Or.inr (C.one_low_size hi hj)⟩
  have hm : C.block l ∈ C.varying a := C.varying_of_ne (by rw [hl]; decide)
  rw [← hset, mem_insert, mem_singleton] at hm
  exact hm.resolve_right (C.singleLow_no_two hj hl)

end FiniteMath.Boundary.Core.SignedCopy
end
