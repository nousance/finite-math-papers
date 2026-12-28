module

public import Review.ExpansionProof.DirectionCount
public import Review.ExpansionProof.DirectionReverse

@[expose] public section

/-!
# Section 17. The extra ternary directions of any signed copy system

The signed copy space and the extra spaces are represented by their allowed
column spaces. Thus a codimension-one subsystem of copy equations is a
one-dimensional extension here. The counts are of actual subspaces.
-/

noncomputable section
namespace FiniteMath.Boundary.Core

open Finset Module
open scoped Classical

variable {m k l : ℕ}

namespace SignedCopy

variable (C : SignedCopy m k)

/-- The count in a form with no division or truncated subtraction. -/
theorem card_extra :
    2 * C.extra.card + 2 * (∏ j, (2^C.size j - 1)) =
      (∏ j, (3^C.size j - 2^C.size j)) + 1 := by
  rw [C.card_extra_words, C.card_nonbinary]

/-- The order of addition and subtraction also covers the all-singleton case. -/
theorem card_extra_eq :
    C.extra.card = ((∏ j, (3^C.size j - 2^C.size j)) + 1 - 2 * (∏ j, (2^C.size j - 1))) / 2 := by
  rw [← C.card_extra, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

theorem card_all_ternary :
    2 * (C.incident ∪ C.extra).card + (∏ j, (2^C.size j - 1)) =
      ∏ j, (3^C.size j - 2^C.size j) := by
  rw [card_union_of_disjoint C.disjoint_incident_extra]
  have h := C.card_extra
  have h' := C.card_incident
  omega

/-- Choosing another ordering or another representative of each copy block
does not affect the list of extra spaces. -/
theorem extra_eq_of_space_eq (B : SignedCopy m l) (h : C.space = B.space) :
    C.extra = B.extra := by
  have hk : k = l := by rw [← C.dim, ← B.dim, h]
  ext V
  rw [C.extra_iff, B.extra_iff, h, hk]

end SignedCopy

/-- A non-sign-spanned space at half the maximal mass belongs to this
construction precisely when it is closed on the ternary grid. The copy
space is unique by the sign-span characterization. -/
theorem exists_extra_iff {V : Space m} :
    (∃ (k : ℕ) (C : SignedCopy m k), V ∈ C.extra) ↔
      Expansion.closed true V ∧ 2 * (accepted V).card = 2^finrank ℝ V ∧ signSpan V ≠ V := by
  constructor
  · rintro ⟨k, C, h⟩
    obtain ⟨_, hd, hc, hs⟩ := C.extra_iff.mp h
    exact ⟨hc, by rw [C.extra_accepted h, C.card, hd, pow_succ'], hs⟩
  · rintro ⟨hc, hh, hs⟩
    obtain ⟨k, C, hk, _, hl, _, _⟩ := half_copy hh hs
    exact ⟨k, C, C.extra_iff.mpr ⟨hl.le, hk.symm, hc, hs⟩⟩

end FiniteMath.Boundary.Core
end
