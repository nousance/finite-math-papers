module

public import Review.ExpansionSuppProof.Oriented
public import Review.ExpansionSuppProof.CoreBridge

@[expose] public section

/-! # Finitely many listed planes up to relabelling -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Supp.C

open Module Finset Core Correction Window Place
open scoped Classical

variable {d : ℕ}

/-- The listed planes which use every coordinate. -/
def templates (d : ℕ) : Set (Σ s, Plane s) :=
  {T | T.1 ≤ 2*d+6 ∧ T.2 ∈ listed T.1 d ∧ ∀ i, i ∈ active T.2}

theorem templates_finite (d : ℕ) : (templates d).Finite := by
  have h : templates d ⊆ ⋃ s ∈ range (2*d+7), (fun V : Core.Space s =>
      (⟨s, perp V⟩ : Σ s, Plane s)) '' (strict s d : Set (Core.Space s)) := by
    rintro ⟨s, H⟩ ⟨h1, h2, -⟩
    refine Set.mem_biUnion (x := s) (mem_coe.mpr (mem_range.mpr (by change s ≤ _ at h1; omega))) ?_
    exact ⟨perp H, mem_coe.mpr (mem_listed.mp h2), by simp only [perp_perp]⟩
  exact ((finite_toSet _).biUnion fun s _ => (finite_toSet _).image _).subset h

theorem templates_cover {m : ℕ} {H : Plane m} (hH : H ∈ listed m d) :
    ∃ T ∈ templates d, ∃ e : Fin T.1 ↪ Fin m, ∀ x, Satisfies H x ↔ Satisfies T.2 (x ∘ e) := by
  have hV := mem_listed.mp hH
  let I := Expansion.active (perp H)
  have h : I.card = I.card := rfl
  have he : inflate h (shrink h (perp H)) = perp H := inflate_shrink h _ subset_rfl
  have hU : shrink h (perp H) ∈ strict I.card d := (strict_inflate h _).mp (by rwa [he])
  refine ⟨⟨I.card, perp (shrink h (perp H))⟩, ⟨strict_active_le hV, ?_, fun i => ?_⟩,
    ⟨fun i => labels h (.inl i), (labels h).injective.comp Sum.inl_injective⟩, fun x => ?_⟩
  · exact mem_listed.mpr (by rwa [perp_perp])
  · change i ∈ active _
    rw [active_eq, perp_perp, active_shrink h (perp H) rfl]
    exact mem_univ i
  · have h1 : x ∈ perp H ↔ projLeft (labels h) x ∈ shrink h (perp H) := by
      rw [← mem_inflate, he]
    change x ∈ perp H ↔ _ ∈ perp (perp (shrink h (perp H)))
    rw [perp_perp, h1]
    rfl

end FiniteMath.Boundary.Expansion.Supp.C
end
