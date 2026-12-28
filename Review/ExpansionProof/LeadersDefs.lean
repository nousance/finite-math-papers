module

public import Review.ExpansionProof.CorrectionDefs
public import Review.ExpansionProof.BiasDefs

@[expose] public section

/-!
# The two leading sign-spanned families

Use the active support and one-zero gain directly on the finite set of
sign-spanned spaces at the cutoff. The sharpness family is the first
discarded positive-gain term at defect two.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Leaders

open Finset Core Correction
open scoped Classical

variable {m d : ℕ} {V : Space m}

/-- The family L in §18. -/
def large (m d : ℕ) : Finset (Space m) :=
  (spanned m d).filter fun V => (active V).card = 2*d+4

/-- The family U in §18. -/
def middle (m d : ℕ) : Finset (Space m) :=
  (spanned m d).filter fun V => (active V).card = 2*d+3 ∧ gain V = 3/2

/-- At defect two one additional copy may attach to a unit position. -/
def sharp (m : ℕ) : Finset (Space m) :=
  (spanned m 2).filter fun V => (active V).card = 6 ∧ gain V = 3/2

@[simp] theorem mem_large :
    V ∈ large m d ↔ V ∈ spanned m d ∧ (active V).card = 2*d+4 := mem_filter

@[simp] theorem mem_middle :
    V ∈ middle m d ↔ V ∈ spanned m d ∧ (active V).card = 2*d+3 ∧ gain V = 3/2 :=
  mem_filter

@[simp] theorem mem_sharp :
    V ∈ sharp m ↔ V ∈ spanned m 2 ∧ (active V).card = 6 ∧ gain V = 3/2 := mem_filter

theorem disjoint_large_middle (m d : ℕ) : Disjoint (large m d) (middle m d) := by
  rw [disjoint_left]
  intro V hv hw
  have := (mem_large.mp hv).2
  have := (mem_middle.mp hw).2.1
  omega

theorem large_full {V : Space (2*d+4)} :
    V ∈ large (2*d+4) d ↔ V ∈ spanned (2*d+4) d ∧ active V = univ := by
  rw [mem_large]
  exact and_congr_right fun _ => ⟨fun h => eq_univ_of_card _ (by rwa [Fintype.card_fin]),
    fun h => by rw [h, card_fin]⟩

theorem middle_full {V : Space (2*d+3)} :
    V ∈ middle (2*d+3) d ↔ V ∈ spanned (2*d+3) d ∧ active V = univ ∧ gain V = 3/2 := by
  rw [mem_middle]
  exact and_congr_right fun _ => and_congr_left' ⟨fun h => eq_univ_of_card _
    (by rwa [Fintype.card_fin]), fun h => by rw [h, card_fin]⟩

theorem sharp_full {V : Space 6} :
    V ∈ sharp 6 ↔ V ∈ spanned 6 2 ∧ active V = univ ∧ gain V = 3/2 := by
  rw [mem_sharp]
  exact and_congr_right fun _ => and_congr_left' ⟨fun h => eq_univ_of_card _
    (by rwa [Fintype.card_fin]), fun h => by rw [h, card_fin]⟩

end FiniteMath.Boundary.Expansion.Leaders
end
