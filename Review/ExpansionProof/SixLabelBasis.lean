module

public import Review.ExpansionProof.SixLabelRows

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

namespace FourCube

/-!
# From a sign-spanned space to a basis and back

A rank-four sign array already contributes eight distinct sign vectors.
It is good exactly when these exhaust its row span. Conversely every
space counted here has an array of this form.
-/

theorem rank_iff_injective (A : Rows m) :
    finrank ℝ (rowSpan A) = 4 ↔ Injective (synth A) := by
  constructor
  · intro h
    have ht := (synth A).finrank_range_add_finrank_ker
    change finrank ℝ (rowSpan A) + _ = _ at ht
    rw [h, finrank_pi, Fintype.card_fin] at ht
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  · intro h
    rw [rowSpan, LinearMap.finrank_range_of_inj h, finrank_pi, Fintype.card_fin]

theorem card_signedRows {A : Rows m} (h : Injective (synth A)) :
    (univ.image (signedRow A)).card = 8 := by
  rw [card_image_of_injective _ (signedRow_injective h)]
  simp [Choice, Index]

theorem signedRows_subset (A : Rows m) :
    univ.image (signedRow A) ⊆ accepted (rowSpan A) :=
  image_subset_iff.mpr (fun q _ => signedRow_mem A q)

theorem accepted_of_eight {A : Rows m} (h : Injective (synth A))
    (hc : (accepted (rowSpan A)).card = 8) :
    accepted (rowSpan A) = univ.image (signedRow A) :=
  (eq_of_subset_of_card_le (signedRows_subset A) (by rw [hc, card_signedRows h])).symm

theorem accepted_of_good {A : Rows m} (hg : Good (rays A)) :
    accepted (rowSpan A) = univ.image (signedRow A) := by
  apply Subset.antisymm _ (signedRows_subset A)
  intro y hy
  obtain ⟨x,hx⟩ := mem_accepted.mp hy
  obtain ⟨q,rfl⟩ := hg.onlyAxes x ((all_tests A x).mpr ⟨y,hx⟩)
  rw [synth_axis] at hx
  exact mem_image.mpr ⟨q, mem_univ _, signs_injective hx⟩

theorem good_iff {A : Rows m} : Good (rays A) ↔ rowSpan A ∈ fourSpaces m := by
  rw [mem_fourSpaces, rank_iff_injective]
  constructor
  · intro hg
    exact ⟨synth_injective hg, active_rowSpan hg, signSpan_rowSpan _,
      by rw [accepted_of_good hg, card_signedRows (synth_injective hg)]⟩
  · rintro ⟨h,-,-,hc⟩
    apply OnlyAxes.good
    intro x hx
    obtain ⟨y,hy⟩ := (all_tests A x).mp hx
    have ha : y ∈ accepted (rowSpan A) := mem_accepted.mpr ⟨x,hy⟩
    rw [accepted_of_eight h hc] at ha
    obtain ⟨q,-,rfl⟩ := mem_image.mp ha
    exact ⟨q, h (hy.trans (synth_axis A q).symm)⟩

theorem rowSpan_eq_span (A : Rows m) :
    rowSpan A = Submodule.span ℝ (Set.range (signs ∘ A)) := by
  apply le_antisymm
  · exact rowSpan_le.mpr (fun i => Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_accepted.mp (row_mem A i)

theorem exists_rows {V : Space m} (h : V ∈ fourSpaces m) :
    ∃ A : Rows m, rowSpan A = V := by
  obtain ⟨hr,-,hs,-⟩ := mem_fourSpaces.mp h
  let v : ↥(accepted V) → (Fin m → ℝ) := fun y => signs y.val
  have hv : Submodule.span ℝ (Set.range v) = V := by
    rw [signSpan, Set.image_eq_range] at hs
    exact hs
  obtain ⟨ι,g,hg,hspan,hi⟩ := exists_linearIndependent' ℝ v
  let : Fintype ι := Fintype.ofInjective g hg
  have hc : Fintype.card ι = 4 := by
    have he := linearIndependent_iff_card_eq_finrank_span.mp hi
    change Fintype.card ι = finrank ℝ (Submodule.span ℝ (Set.range (v ∘ g))) at he
    rw [hspan, hv, hr] at he
    exact he
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (g (e i)).val, ?_⟩
  rw [rowSpan_eq_span]
  change Submodule.span ℝ (Set.range ((v ∘ g) ∘ e)) = V
  rw [e.surjective.range_comp, hspan, hv]

end FourCube

end FiniteMath.Boundary.Expansion.Sixth
end
