module

public import Review.ExpansionProof.DirectionSpaces

@[expose] public section

/-! # Normalizing the image of a ternary word in the quotient -/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Module Finset
open Expansion (closed gridSpan wordVec)
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k) {V : Space m}

private theorem difference_digit {x y : ℝ} (hx : x = 0 ∨ x = 1 ∨ x = -1)
    (hy : y = 0 ∨ y = 1 ∨ y = -1) (hle : y ≤ x) :
    ∃ z : Fin 3, x = y + (z.val : ℝ) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | refine ⟨0, ?_⟩; norm_num; done
          | refine ⟨1, ?_⟩; norm_num; done
          | refine ⟨2, ?_⟩; norm_num; done
          | norm_num at hle

/-- Translate the oriented entries in each block down by their minimum.
The resulting digits are ordinary natural numbers in the range 0 through 2. -/
theorem normalize_ternary {x : Fin m → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) :
    ∃ a : Word m, C.normalized a ∧ ∃ v : Fin k → ℝ,
      ∀ i, sign (C.orient i) * x i = v (C.block i) + ((a i).val : ℝ) := by
  let y := fun i => sign (C.orient i) * x i
  have hmin (j : Fin k) : ∃ i, C.block i = j ∧ ∀ t, C.block t = j → y i ≤ y t := by
    let S := univ.filter (fun i => C.block i = j)
    have hs : S.Nonempty := ⟨C.rep j, mem_filter.mpr ⟨mem_univ _, C.block_rep _⟩⟩
    obtain ⟨i, hi, h⟩ := exists_min_image S y hs
    exact ⟨i, (mem_filter.mp hi).2, fun t ht => h t (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩
  choose f hf hf' using hmin
  have hd (i : Fin m) : ∃ z : Fin 3, y i = y (f (C.block i)) + (z.val : ℝ) :=
    difference_digit (C.oriented_ternary hx _) (C.oriented_ternary hx _) (hf' _ i rfl)
  choose a ha using hd
  refine ⟨a, ?_, y ∘ f, ha⟩
  intro j
  refine ⟨f j, hf j, ?_⟩
  have he := ha (f j)
  rw [hf] at he
  exact Fin.ext (Nat.cast_eq_zero (R := ℝ) |>.mp (left_eq_add.mp he))

theorem wordVec_ternary (w : Word m) (i) :
    wordVec w i = 0 ∨ wordVec w i = 1 ∨ wordVec w i = -1 := by
  simp only [wordVec, vector]
  generalize w i = z
  fin_cases z <;> norm_num [letter]

theorem extend_wordVec (w : Word m) :
    ∃ a : Word m, C.normalized a ∧ C.extend (C.direction a) = C.extend (wordVec w) := by
  obtain ⟨a, ha, v, hv⟩ := C.normalize_ternary (wordVec_ternary w)
  have he : wordVec w = C.direction a + C.lift (fun j => v j + 1) := by
    funext i
    apply mul_left_cancel₀ (sign_ne_zero (C.orient i))
    rw [hv, Pi.add_apply, mul_add, C.orient_direction, lift_apply, C.orient_twice]
    ring
  have hl : C.lift (fun j => v j + 1) ∈ C.space := ⟨_, rfl⟩
  refine ⟨a, ha, le_antisymm (C.extend_le.mpr ⟨C.le_extend _, ?_⟩)
    (C.extend_le.mpr ⟨C.le_extend _, ?_⟩)⟩
  · rw [he]
    simpa only [add_sub_cancel_right] using (C.extend _).sub_mem
      (C.mem_extend (C.direction a + C.lift (fun j => v j + 1))) (C.le_extend _ hl)
  · rw [he]
    exact (C.extend _).add_mem (C.mem_extend _) (C.le_extend _ hl)

/-- Exactly the ternary-closed immediate extensions which fail to be
spanned by signs appear among the nonbinary directions. -/
theorem extra_iff :
    V ∈ C.extra ↔ C.space ≤ V ∧ finrank ℝ V = k + 1 ∧ closed true V ∧ signSpan V ≠ V := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := C.mem_extra.mp h
    refine ⟨C.le_extend _, C.dim_extend (C.direction_not_mem ha), C.direction_closed _, ?_⟩
    rw [C.direction_span ha]
    exact fun he => C.direction_not_mem ha (he.symm ▸ C.mem_extend _)
  · rintro ⟨hl, hd, hc, hs⟩
    have hw : ∃ w : Word m, wordVec w ∈ V ∧ wordVec w ∉ C.space := by
      by_contra! h
      have hle : gridSpan true V ≤ C.space := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨w, ⟨_, hw⟩, rfl⟩
        exact h w hw
      have he : V = C.space := le_antisymm (hc.ge.trans hle) hl
      rw [he, C.dim] at hd
      omega
    obtain ⟨w, hw, hn⟩ := hw
    obtain ⟨a, ha, he⟩ := C.extend_wordVec w
    have hev := he.trans (Submodule.eq_of_le_of_finrank_eq
      (C.extend_le.mpr ⟨hl, hw⟩) ((C.dim_extend hn).trans hd.symm))
    exact C.mem_extra.mpr ⟨a, C.nonbinary_of_not_spanned ha (by rw [hev]; exact hs), hev⟩

/-- Every immediate closed extension on the ternary grid occurs once in one
of the two disjoint lists of spaces. -/
theorem incident_or_extra_iff :
    V ∈ C.incident ∪ C.extra ↔ C.space ≤ V ∧ finrank ℝ V = k+1 ∧ closed true V := by
  rw [mem_union, C.incident_iff_closed, C.extra_iff]
  constructor
  · rintro (⟨hl, hd, hs⟩ | ⟨hl, hd, hc, _⟩)
    · exact ⟨hl, hd, le_antisymm (Expansion.gridSpan_le _ _)
        (hs.ge.trans (Expansion.signSpan_le_grid _ _))⟩
    · exact ⟨hl, hd, hc⟩
  · rintro ⟨hl, hd, hc⟩
    by_cases hs : signSpan V = V
    · exact Or.inl ⟨hl, hd, hs⟩
    · exact Or.inr ⟨hl, hd, hc, hs⟩

theorem disjoint_incident_extra : Disjoint C.incident C.extra :=
  disjoint_left.mpr fun _ hi he => (C.extra_iff.mp he).2.2.2 (C.incident_iff_closed.mp hi).2.2

end FiniteMath.Boundary.Core.SignedCopy
end
