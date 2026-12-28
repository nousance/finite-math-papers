module
public import Review.ExpansionProof.CoreFair

public import Review.ExpansionProof.ExpansionDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Module Finset Function
open scoped Classical

variable {m k : ℕ}

theorem grid_asWord (D : Bool) (x : Fin m → Bool) : grid D (Core.asWord x) := by
  right
  intro i
  unfold Core.asWord
  cases x i <;> decide

theorem exists_asWord {y : Word m} (h : grid false y) :
    ∃ x, Core.asWord x = y := by
  have h' := h.resolve_left (by decide)
  refine ⟨fun i => decide (y i = 1), ?_⟩
  funext i
  have hi := h' i
  change (if decide (y i = 1) then 1 else 2) = y i
  generalize y i = a at *
  fin_cases a <;> simp_all

theorem signSpan_le_grid (D : Bool) (V : Core.Space m) :
    Core.signSpan V ≤ gridSpan D V := by
  apply Submodule.span_mono
  rintro _ ⟨x,hx,rfl⟩
  have he : wordVec (Core.asWord x) = Core.signs x := Core.asWord_value x
  exact ⟨Core.asWord x, ⟨grid_asWord D x,he.symm ▸ Core.mem_accepted.mp hx⟩, he⟩

theorem gridSpan_sign (V : Core.Space m) : gridSpan false V = Core.signSpan V := by
  refine le_antisymm ?_ (signSpan_le_grid false V)
  apply Submodule.span_mono
  rintro _ ⟨y,⟨hy,hV⟩,rfl⟩
  obtain ⟨x,rfl⟩ := exists_asWord hy
  have he : wordVec (Core.asWord x) = Core.signs x := Core.asWord_value x
  exact ⟨x,Core.mem_accepted.mpr (he ▸ hV),he.symm⟩

theorem accepted_gridSpan (D : Bool) (V : Core.Space m) :
    Core.accepted (gridSpan D V) = Core.accepted V := by
  have hle : gridSpan D V ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y,⟨_,hy⟩,rfl⟩
    exact hy
  exact Subset.antisymm (Core.accepted_mono hle)
    (by simpa only [Core.accepted_signSpan] using Core.accepted_mono (signSpan_le_grid D V))

end FiniteMath.Boundary.Expansion
end
