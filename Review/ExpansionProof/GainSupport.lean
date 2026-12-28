module

public import Review.ExpansionProof.Gain
public import Review.ExpansionProof.PartitionSupport

@[expose] public section

/-!
# Support of the nonbinary directions and the defect-one exception

A normalized word has at least one zero per block. When the total copy
defect is two, there are just enough remaining positions for the digits
1 and 2 required in a nonbinary code. All such directions are maximal.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Finset Expansion
open scoped Classical

variable {m k d : ℕ} (C : SignedCopy m k) {a : Word m} {V : Space m}

theorem maximal_of_defect_one (hd : k + 2 = m) (ha : C.nonbinary a) :
    C.maximalDirection a := by
  choose r hr hz using ha.1
  have hinj : Function.Injective r := Function.LeftInverse.injective hr
  let R := univ.image r
  have hR : R.card = k := by rw [show R = _ from rfl, card_image_of_injective _ hinj, card_fin]
  have h₀ (l) (hl : a l ≠ 0) : l ∈ Rᶜ := by
    apply mem_compl.mpr
    intro h
    obtain ⟨b, _, rfl⟩ := mem_image.mp h
    exact hl (hz b)
  obtain ⟨i, hi⟩ := ha.2.1
  obtain ⟨j, hj⟩ := ha.2.2
  have hne : i ≠ j := by intro he; simp [he, hj] at hi
  have he : ({i, j} : Finset _) = Rᶜ := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (h₀ i (by rw [hi]; decide))
        (singleton_subset_iff.mpr (h₀ j (by rw [hj]; decide)))
    · rw [card_pair hne, card_compl, Fintype.card_fin]
      omega
  have hchoice (l) (hl : a l ≠ 0) : l = i ∨ l = j := by
    have h := h₀ l hl
    rwa [← he, mem_insert, mem_singleton] at h
  refine ⟨i, C.block j, ?_, ?_, ?_⟩
  · intro l
    constructor
    · intro hl
      exact (hchoice l (by rw [hl]; decide)).resolve_right (fun h => by simp [h, hj] at hl)
    · rintro rfl
      exact hi
  · intro l hl
    have h := (hchoice l (by rw [hl]; decide)).resolve_left (fun h => by simp [h, hi] at hl)
    exact congrArg _ h
  · by_cases hb : C.block j = C.block i
    · exact Or.inl hb
    right
    have H : C.labels (C.block i) = {i, r (C.block i)} := by
      ext l
      rw [C.mem_labels, mem_insert, mem_singleton]
      constructor
      · intro hl
        by_cases h : l ∈ R
        · obtain ⟨b, _, rfl⟩ := mem_image.mp h
          exact Or.inr (congrArg r ((hr b).symm.trans hl))
        · have h' := mem_compl.mpr h
          rw [← he, mem_insert, mem_singleton] at h'
          exact Or.inl (h'.resolve_right fun h => hb (h ▸ hl))
      · rintro (rfl | rfl)
        · rfl
        · exact hr _
    rw [← C.card_labels, H, card_pair]
    exact fun h => by rw [h, hz] at hi; contradiction

theorem extra_gain_defect_one (hd : k + 2 = m) (hV : V ∈ C.extra) : gain V = 2 := by
  obtain ⟨a, ha, rfl⟩ := C.mem_extra.mp hV
  exact (C.direction_gain_eq_two_iff ha).mpr (C.maximal_of_defect_one hd ha)

open Expansion.Sixth.Triples in
theorem support_eq (hd : k + (d+1) = m) :
    (active C.space).card = (nonsingletons C).card + (d+1) := by
  have h := sum_add_sum_compl (nonsingletons C) C.size
  have hl := card_le_univ (nonsingletons C)
  rw [Fintype.card_fin] at hl
  have he : ∑ j ∈ (nonsingletons C)ᶜ, C.size j = (nonsingletons C)ᶜ.card * 1 :=
    sum_const_nat (fun j hj => size_of_singleton C j (mem_compl.mp hj))
  rw [he, card_compl, Fintype.card_fin, mul_one, sum_size, ← card_active] at h
  omega

open Expansion.Sixth.Triples in
theorem copy_support (hd : k + (d+1) = m) :
    d+2 ≤ (active C.space).card ∧ (active C.space).card ≤ 2*d+2 := by
  have he := C.support_eq hd
  have hn : (nonsingletons C).card ≠ 0 := by
    intro h
    rw [card_active, card_eq_zero.mp h, sum_empty, card_empty] at he
    omega
  have hu := Partition.active_bound (Partition.mem_family.mpr ⟨k, C, hd, rfl⟩)
  omega

theorem extra_support (hd : k + (d+1) = m) (hV : V ∈ C.extra) :
    d+2 ≤ (active V).card ∧ (active V).card ≤ 2*d+2 := by
  rw [C.extra_active hV]
  exact C.copy_support hd

end FiniteMath.Boundary.Core.SignedCopy
end
