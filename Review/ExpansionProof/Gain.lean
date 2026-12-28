module

public import Review.ExpansionProof.GainLabels

@[expose] public section

/-!
# The maximal one-zero gain in a nonbinary direction

One varying block gives gain two precisely when it has a unique middle
label. With two varying blocks the width-one block must be a pair and
the other block must use the two endpoints. All remaining cases have
gain at most one.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Finset Expansion
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k) {a : Word m} {i : Fin m} {b : Fin k}
    {V : Space m}

theorem varying_marked (ha : C.nonbinary a) (h : C.marked a i b) :
    C.varying a = {b, C.block i} := by
  obtain ⟨r, hr⟩ := ha.2.2
  apply Subset.antisymm
  · intro j hj
    obtain ⟨s, rfl, hs⟩ := C.mem_varying.mp hj
    rw [mem_insert, mem_singleton]
    have hd : a s = 1 ∨ a s = 2 := by
      generalize a s = d at hs ⊢
      fin_cases d <;> simp_all
    rcases hd with hd | hd
    · exact Or.inr (congrArg _ ((h.1 s).mp hd))
    · exact Or.inl (h.2.1 s hd)
  · exact insert_subset (C.mem_varying.mpr ⟨r, h.2.1 r hr, by rw [hr]; decide⟩)
      (singleton_subset_iff.mpr (C.varying_of_ne (by rw [(h.1 i).mpr rfl]; decide)))

theorem gain_of_marked (ha : C.nonbinary a) (h : C.marked a i b) :
    gain (C.extend (C.direction a)) = 2 := by
  have hv := C.varying_marked ha h
  rw [C.direction_gain ha]
  by_cases hb : b = C.block i
  · rw [hb, insert_eq_of_mem (mem_singleton_self _)] at hv
    have ht : (C.varying a).card = 1 := by rw [hv, card_singleton]
    have he : C.eligible a = {i} := by
      apply Subset.antisymm
      · intro j hj
        exact mem_singleton.mpr (uniqueOne.eq
          ((C.mem_eligible.mp hj).resolve_right (C.no_low_of_one_block ha ht)) h.1)
      · exact singleton_subset_iff.mpr (C.mem_eligible.mpr (Or.inl h.1))
    norm_num [ht, he]
  · have hp := C.low_of_size_two ha.1 h.1 (h.2.2.resolve_left hb)
    have he : (C.eligible a).card = 2 := le_antisymm (C.eligible_card_le ha) hp
    rw [he, hv, card_pair hb]
    norm_num

theorem gain_le_one_of_unmarked (ha : C.nonbinary a) (h : ¬ C.maximalDirection a) :
    gain (C.extend (C.direction a)) ≤ 1 := by
  rw [C.direction_gain ha]
  have hp := C.varying_pos ha
  rcases lt_trichotomy (C.varying a).card 2 with ht | ht | ht
  · have he : C.eligible a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun i hi => h ⟨i, C.block i, C.marked_of_one_block ha (by omega) hi⟩
    simp [he]
  · have he : (C.eligible a).card ≤ 1 := le_of_not_gt fun he => h (C.maximal_of_two_blocks ha ht he)
    have he' : ((C.eligible a).card : ℝ) ≤ 1 := by exact_mod_cast he
    norm_num [ht]
    linarith
  · have h₁ : ((C.eligible a).card : ℝ) ≤ 2 := by exact_mod_cast C.eligible_card_le ha
    have h₂ := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 3 ≤ (C.varying a).card by omega)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith

theorem direction_gain_eq_two_iff (ha : C.nonbinary a) :
    gain (C.extend (C.direction a)) = 2 ↔ C.maximalDirection a := by
  constructor
  · intro h
    by_contra hn
    linarith [C.gain_le_one_of_unmarked ha hn]
  · rintro ⟨i, b, h⟩
    exact C.gain_of_marked ha h

theorem extra_gain_cases (hV : V ∈ C.extra) : gain V = 2 ∨ gain V ≤ 1 := by
  obtain ⟨a, ha, rfl⟩ := C.mem_extra.mp hV
  by_cases h : C.maximalDirection a
  · exact Or.inl ((C.direction_gain_eq_two_iff ha).mpr h)
  · exact Or.inr (C.gain_le_one_of_unmarked ha h)

theorem extra_gain_le (hV : V ∈ C.extra) : gain V ≤ 2 := by
  rcases C.extra_gain_cases hV with h | h <;> linarith

/-- Equality is intrinsic to the space. Equivalently any representative
of this quotient direction has one of the two marked shapes. -/
theorem extra_gain_eq_two_iff (hV : V ∈ C.extra) :
    gain V = 2 ↔ ∃ a, C.nonbinary a ∧ C.maximalDirection a ∧ C.extend (C.direction a) = V := by
  constructor
  · obtain ⟨a, ha, rfl⟩ := C.mem_extra.mp hV
    exact fun he => ⟨a, ha, (C.direction_gain_eq_two_iff ha).mp he, rfl⟩
  · rintro ⟨a, ha, h, rfl⟩
    exact (C.direction_gain_eq_two_iff ha).mpr h

end FiniteMath.Boundary.Core.SignedCopy
end
