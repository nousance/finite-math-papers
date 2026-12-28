module

public import Review.ExpansionProof.CoreExpansion
public import Review.ExpansionProof.CoreCopies

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

/-- Fully active sign-spanned spaces which achieve half the pivot bound in
dimension four. The ambient dimension can include signed copies. -/
def fourSpaces (m : ℕ) : Finset (Space m) :=
  letI := finiteClosed false (fun V : Space m => finrank ℝ V = 4 ∧
    active V = univ ∧ signSpan V = V ∧ (accepted V).card = 8)
    (fun V h => by rw [closed, gridSpan_sign, h.2.2.1])
  univ.image (Subtype.val (p := fun V : Space m => finrank ℝ V = 4 ∧
    active V = univ ∧ signSpan V = V ∧ (accepted V).card = 8))

@[simp] theorem mem_fourSpaces {V : Space m} :
    V ∈ fourSpaces m ↔ finrank ℝ V = 4 ∧ active V = univ ∧
      signSpan V = V ∧ (accepted V).card = 8 := by
  unfold fourSpaces
  rw [mem_image]
  constructor
  · intro h
    obtain ⟨W, -, rfl⟩ := h
    exact W.property
  · exact fun h => ⟨⟨V, h⟩, by simp, rfl⟩

end FiniteMath.Boundary.Expansion.Sixth
end
