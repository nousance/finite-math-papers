module

public import Review.ExpansionProof.LiftFormula
public import Review.ExpansionProof.SixLabelCores
public import Review.ExpansionProof.PentCount
public import Review.ExpansionProof.Hexad
public import Review.ExpansionProof.Reduced

@[expose] public section

/-! # Proposition 12

The free-dimension bound exhausts the cases. The three labelled
classifications count the actual core sets at every support and
defect. Substituting those counts into the lift formula gives the six
rows, including the two different eight-label possibilities.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Core Correction
open scoped Classical

variable {m d s r : ℕ}

theorem core_sizes (h : (cores s r).Nonempty) :
    s = 4 + r ∨ s = 5 + r ∨ s = 6 + r := by
  obtain ⟨V, hv⟩ := h
  obtain ⟨hr, hd, hs, hc⟩ := mem_cores.mp hv
  obtain ⟨P⟩ := exists_chart V
  have := hr.free_bounds P hs hc
  omega

theorem card_cores (s r : ℕ) : (cores s r).card = rowCounts s r := by
  by_cases hs : s = 4 + r ∨ s = 5 + r ∨ s = 6 + r
  · rcases hs with h | h | h
    case' inl => rw [card_cores_four s r h]
    case' inr.inl => rw [card_cores_five s r h]
    case' inr.inr => rw [card_cores_six s r h]
    all_goals
      subst s
      by_cases hr : r ≤ 4
      · interval_cases r <;> decide
      · simp only [rowCounts, row, Pi.add_apply]
        repeat rw [ite_eq_right (by omega)]
  · have h : cores s r = ∅ := not_nonempty_iff_eq_empty.mp (mt core_sizes hs)
    rw [h, card_empty]
    simp only [rowCounts, row, Pi.add_apply]
    repeat rw [ite_eq_right (by omega)]

/-- The six-row signed lift count for arbitrary admissible ambient defect. -/
theorem card_spanned_six (h : d ≤ m) : (spanned m d).card = sixRows m d :=
  card_spanned_of_counts card_cores h

/-- The same formula also gives zero when the ambient defect is impossible. -/
theorem card_spanned_eq_sixRows (m d : ℕ) : (spanned m d).card = sixRows m d := by
  rcases le_or_gt d m with h | h
  · exact card_spanned_six h
  · rw [spanned_empty_of_lt h, card_empty, sixRows_of_lt h]

end FiniteMath.Boundary.Expansion.Lift
end
