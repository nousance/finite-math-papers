module

public import Review.ExpansionProof.SixthDefs

@[expose] public section

/-! # Incidence weights in the corank-two expansion

The list has two layers. Each relation plane is minimal. For the tail at
defect two a signed copy system receives one minus its number of predecessors.
For the tail at defect three it is minimal, so subtracting this tail removes
one more unit from its coefficient.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset
open scoped Classical

variable {m d : ℕ}

theorem weight_min {i : Witness false (1/8) m d}
    (h : finrank ℝ (space i) + d = m) : w i = 1 := by
  have he : univ.filter (fun j => j < i) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro j hj
    have hl : space i < space j := (mem_filter.mp hj).2
    have := Submodule.finrank_lt_finrank_of_lt hl
    have := (space_listed j).2.1
    omega
  rw [w_rec, he, sum_empty, sub_zero]

theorem pred_dim {i j : Witness false (1/8) m 2} (h : j < i) :
    finrank ℝ (space j) + 2 = m := by
  have hl := Submodule.finrank_lt_finrank_of_lt (show space i < space j from h)
  have hi := defect_le (space_listed i).2.2
  have hj := (space_listed j).2.1
  omega

theorem pred_image {i : Witness false (1/8) m 2} (h : finrank ℝ (space i) + 3 = m) :
    (univ.filter (fun j => j < i)).image space =
      (planes m 2).filter (fun U => space i ≤ U) := by
  ext U
  rw [mem_image, mem_filter, mem_planes]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' := (mem_filter.mp hj).2
    exact ⟨⟨(space_listed j).1, pred_dim hj', (space_listed j).2.2⟩, witness_le_iff.mp hj'.le⟩
  · rintro ⟨⟨hc, hd, hf⟩, hl⟩
    let j : Witness false (1/8) m 2 := OrderDual.toDual ⟨U, hc, hd.le, hf⟩
    have hne : space i ≠ U := by
      intro he
      rw [he] at h
      omega
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, show space i < U from lt_of_le_of_ne hl hne⟩, rfl⟩

theorem weight_three {i : Witness false (1/8) m 2}
    (h : finrank ℝ (space i) + 3 = m) : w i = 1 - predCount (space i) := by
  rw [w_rec, sum_eq_card_nsmul (b := (1 : ℝ))
    (fun j hj => weight_min (pred_dim (mem_filter.mp hj).2)), nsmul_eq_mul, mul_one,
    predCount, ← pred_image h, card_image_of_injective _ space_injective]

theorem weight_copy (C : Core.SignedCopy m d) (h : d + 3 = m)
    {i : Witness false (1/8) m 2} (hi : space i = C.space) :
    w i = 1 - C.incident.card := by
  rw [weight_three (by rw [hi, C.dim, h]), hi, predCount_copy C h]

private theorem sum_planes (m d : ℕ) (hd : 2 ≤ d) (g : Core.Space m → ℝ) :
    (∑ i : Witness false (1/8) m 2 with finrank ℝ (space i) + d = m, g (space i)) =
      ∑ V ∈ planes m d, g V := by
  apply sum_bij (fun i _ => space i)
  · intro i hi
    exact mem_planes.mpr ⟨(space_listed i).1, (mem_filter.mp hi).2, (space_listed i).2.2⟩
  · exact fun _ _ _ _ h => space_injective h
  · intro V hV
    obtain ⟨hc, he, hf⟩ := mem_planes.mp hV
    exact ⟨OrderDual.toDual ⟨V, hc, by omega, hf⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  · exact fun _ _ => rfl

/-- Split the tail into the two exact dimensions before applying any entry law. -/
theorem sum_tail (m : ℕ) (g : Core.Space m → ℝ) :
    (∑ i : Witness false (1/8) m 2, w i * g (space i)) =
      (∑ V ∈ planes m 2, g V) + ∑ V ∈ planes m 3, (1 - predCount V) * g V := by
  rw [← sum_planes m 2 le_rfl g, ← sum_planes m 3 (by decide) (fun V => (1 - predCount V) * g V),
    sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hi := (space_listed i).2.1
  have hf := defect_le (space_listed i).2.2
  by_cases h : finrank ℝ (space i) + 2 = m
  · have hn : finrank ℝ (space i) + 3 ≠ m := by omega
    rw [ite_eq_left h, ite_eq_right hn, weight_min h, one_mul, add_zero]
  · have he : finrank ℝ (space i) + 3 = m := by omega
    rw [ite_eq_right h, ite_eq_left he, weight_three he, zero_add]

theorem sum_next (m : ℕ) (g : Core.Space m → ℝ) :
    (∑ i : Witness false (1/8) m 3, w i * g (space i)) =
      ∑ V ∈ planes m 3, g V := by
  apply sum_bij (fun i _ => space i)
  · intro i _
    have hi := (space_listed i).2.1
    have hf := defect_le (space_listed i).2.2
    exact mem_planes.mpr ⟨(space_listed i).1, by omega, (space_listed i).2.2⟩
  · exact fun _ _ _ _ h => space_injective h
  · intro V hV
    obtain ⟨hc, he, hf⟩ := mem_planes.mp hV
    exact ⟨OrderDual.toDual ⟨V, hc, he.le, hf⟩, mem_univ _, rfl⟩
  · intro i _
    have hi := (space_listed i).2.1
    have hf := defect_le (space_listed i).2.2
    rw [weight_min (by omega), one_mul]

/-- On fair signs the correction is constant on a fixed incidence class.
The parameter e is one for the tail and zero for the point. -/
def oneSide (m l : ℕ) (e : ℝ) : ℝ :=
  (∑ V ∈ planes m 2, (fair V) ^ l) +
    ∑ V ∈ planes m 3, (e - predCount V) * (1/8 : ℝ) ^ l

theorem Z_tail (m l : ℕ) :
    Z false (1/8) m 2 l 0 (1/2) (1/2) = oneSide m l 1 := by
  rw [Z, sum_tail m (fun V => actual 0 (1/2) (1/2) V ^ l), oneSide]
  congr 1
  · exact sum_congr rfl fun V _ => congrArg (· ^ l) (Core.column_fair V)
  · apply sum_congr rfl
    intro V hV
    rw [show actual 0 (1/2) (1/2) V = fair V from Core.column_fair V, fair_three hV]

theorem Z_point (m l : ℕ) :
    Z false (1/8) m 2 l 0 (1/2) (1/2) - Z false (1/8) m 3 l 0 (1/2) (1/2) =
      oneSide m l 0 := by
  rw [Z_tail, Z, sum_next m (fun V => actual 0 (1/2) (1/2) V ^ l), oneSide, oneSide,
    add_sub_assoc, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro V hV
  rw [show actual 0 (1/2) (1/2) V = fair V from Core.column_fair V, fair_three hV]
  ring

end FiniteMath.Boundary.Expansion.Sixth
end
