module

public import Review.ExpansionProof.LiftGainExtrema
public import Review.ExpansionProof.WindowDefs

@[expose] public section

/-! # Sign-spanned terms outside the leading families -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Core Finset Lift Correction
open scoped Classical

variable {m d : ℕ} {V : Space m} {sharp : Bool}

theorem discarded_spanned (hd : 0 < d) (hV : V ∈ spanned m d)
    (notL : V ∉ Leaders.large m d) (notU : V ∉ Leaders.middle m d)
    (hs : sharp = true → d = 2) (notS : sharp = true → V ∉ Leaders.sharp m) :
    discarded sharp d (active V).card (gain V) := by
  obtain ⟨hl,hu,hg,-⟩ := support_profile hV
  have hd' : d ≠ 1 := by
    rintro rfl
    exact notU (Leaders.mem_middle.mpr ⟨hV,spanned_one hV⟩)
  have ha : (active V).card ≠ 2*d+4 := fun he => notL (Leaders.mem_large.mpr ⟨hV,he⟩)
  refine ⟨by omega,fun he => (hd' he).elim,?_⟩
  rcases hg with h|⟨h,-,hb⟩
  · rw [h]
    by_cases he : (active V).card = 2*d+3
    · exact Or.inr ⟨by omega,he,rfl⟩
    · exact Or.inl ⟨by omega,by norm_num,fun _ _ => by norm_num⟩
  · have hn : (active V).card ≠ 2*d+3 :=
      fun he => notU (Leaders.mem_middle.mpr ⟨hV,he,h⟩)
    refine Or.inl ⟨by omega,h.le,?_⟩
    intro he ha'
    have hV' : V ∈ spanned m 2 := hs he ▸ hV
    exact (notS he (Leaders.mem_sharp.mpr ⟨hV',ha',h⟩)).elim

end FiniteMath.Boundary.Expansion.Window
end
