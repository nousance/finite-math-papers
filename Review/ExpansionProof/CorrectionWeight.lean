module

public import Review.ExpansionProof.CorrectionFamilies

@[expose] public section

/-! # Incidence at the half-mass cutoff

Weights are taken in the original order on actual relation spaces. Every
strict predecessor of a signed copy system has defect d. At this cutoff
there are no other nontrivial intervals.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Correction

open Module Finset Core
open scoped Classical

variable {m d k : ℕ}

/-- The witness list at fixed principal defect d with required defect k. -/
abbrev ListAt (m d k : ℕ) := Witness true (cutoff d) m k

theorem weight_min {i : ListAt m d k} (h : finrank ℝ (space i) + k = m) :
    w i = 1 := by
  have he : univ.filter (fun j => j < i) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro j hj
    have hl : space i < space j := (mem_filter.mp hj).2
    have := Submodule.finrank_lt_finrank_of_lt hl
    have := (space_listed j).2.1
    omega
  rw [w_rec, he, sum_empty, sub_zero]

theorem pred_dim {i j : ListAt m d d} (h : j < i) :
    finrank ℝ (space j) + d = m := by
  have hl := Submodule.finrank_lt_finrank_of_lt (show space i < space j from h)
  have hi := defect_le (space_listed i).2.2
  have hj := (space_listed j).2.1
  omega

theorem pred_image {i : ListAt m d d} (h : space i ∈ copies m d) :
    (univ.filter (fun j => j < i)).image space =
      (principal m d).filter (fun U => space i ≤ U) := by
  ext U
  rw [mem_image, mem_filter, mem_principal]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' := (mem_filter.mp hj).2
    exact ⟨⟨(space_listed j).1, pred_dim hj', (space_listed j).2.2⟩, witness_le_iff.mp hj'.le⟩
  · rintro ⟨⟨hc, hd, hf⟩, hl⟩
    let j : ListAt m d d := OrderDual.toDual ⟨U, hc, hd.le, hf⟩
    have hne : space i ≠ U := by
      have he := (copies_iff.mp h).1
      intro he'
      rw [he'] at he
      omega
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, show space i < U from lt_of_le_of_ne hl hne⟩, rfl⟩

theorem weight_copies {i : ListAt m d d} (h : space i ∈ copies m d) :
    w i = 1 - r (space i) - (extra (space i)).card := by
  rw [w_rec, sum_eq_card_nsmul (b := (1 : ℝ))
    (fun j hj => weight_min (pred_dim (mem_filter.mp hj).2)), nsmul_eq_mul, mul_one,
    ← card_image_of_injective _ space_injective, pred_image h, pred_count h,
    Nat.cast_add, sub_add_eq_sub_sub]

theorem sum_tail (m d : ℕ) (f : Space m → ℝ) :
    (∑ i : ListAt m d d, w i * f (space i)) =
      (∑ V ∈ principal m d, f V) +
        ∑ W ∈ copies m d, (1 - r W - (extra W).card : ℝ) * f W := by
  rw [← sum_filter_add_sum_filter_not (univ : Finset (ListAt m d d))
    (fun i => finrank ℝ (space i) + d = m)]
  congr 1
  · apply sum_bij (fun i _ => space i)
    · intro i hi
      exact mem_principal.mpr ⟨(space_listed i).1, (mem_filter.mp hi).2, (space_listed i).2.2⟩
    · exact fun _ _ _ _ he => space_injective he
    · intro V hV
      obtain ⟨hc, hd, hf⟩ := mem_principal.mp hV
      exact ⟨OrderDual.toDual ⟨V, hc, hd.le, hf⟩, mem_filter.mpr ⟨mem_univ _, hd⟩, rfl⟩
    · intro i hi
      rw [weight_min (mem_filter.mp hi).2, one_mul]
  · have hc (i : ListAt m d d) (hi : ¬ finrank ℝ (space i) + d = m) :
        space i ∈ copies m d := by
      have hl := (space_listed i).2.1
      have hu := defect_le (space_listed i).2.2
      exact copies_iff.mpr ⟨by omega, (space_listed i).2.2⟩
    apply sum_bij (fun i _ => space i)
    · exact fun i hi => hc i (mem_filter.mp hi).2
    · exact fun _ _ _ _ he => space_injective he
    · intro W hW
      obtain ⟨hd, hf⟩ := copies_iff.mp hW
      have hn : ¬ finrank ℝ W + d = m := by omega
      exact ⟨OrderDual.toDual ⟨W, closed_copies hW, by omega, hf⟩,
        mem_filter.mpr ⟨mem_univ _, hn⟩, rfl⟩
    · intro i hi
      rw [weight_copies (hc i (mem_filter.mp hi).2)]

theorem sum_next (m d : ℕ) (f : Space m → ℝ) :
    (∑ i : ListAt m d (d+1), w i * f (space i)) =
      ∑ W ∈ copies m d, f W := by
  have he (i : ListAt m d (d+1)) : finrank ℝ (space i) + (d+1) = m :=
    le_antisymm (space_listed i).2.1 (defect_le (space_listed i).2.2)
  apply sum_bij (fun i _ => space i)
  · exact fun i _ => copies_iff.mpr ⟨he i, (space_listed i).2.2⟩
  · exact fun _ _ _ _ h => space_injective h
  · intro W hW
    obtain ⟨hd, hf⟩ := copies_iff.mp hW
    exact ⟨OrderDual.toDual ⟨W, closed_copies hW, hd.le, hf⟩, mem_univ _, rfl⟩
  · intro i _
    rw [weight_min (he i), one_mul]

/-- No term can occur at higher defects. -/
theorem Z_zero (hd : d + 1 < k) (m n : ℕ) (ρ p b : ℝ) :
    Z true (cutoff d) m k n ρ p b = 0 := by
  apply sum_eq_zero
  intro i _
  have h₁ := (space_listed i).2.1
  have h₂ := defect_le (space_listed i).2.2
  omega

end FiniteMath.Boundary.Expansion.Correction
end
