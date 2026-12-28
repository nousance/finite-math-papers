module

public import Review.ExpansionProof.ExpansionWitness

@[expose] public section

/-! # Local rank defects and their closed spaces -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Module Finset
open scoped Classical

variable {m l k s S : ℕ} {x : Sample m l} {D : Bool} {B : ℝ}

/-- Restriction of one column to the selected labels. -/
def restrictRows (I : Finset (Fin m)) : (Fin m → ℝ) →ₗ[ℝ] (I → ℝ) :=
  LinearMap.funLeft ℝ ℝ Subtype.val

/-- Extending the allowed space freely off the selected rows preserves
its codimension. Restriction followed by passage to the quotient is onto. -/
theorem restrictRows_dim (I : Finset (Fin m)) (U : Submodule ℝ (I → ℝ)) :
    finrank ℝ (U.comap (restrictRows I)) + I.card = finrank ℝ U + m := by
  have hs : Function.Surjective (restrictRows I) :=
    Subtype.val_injective.surjective_comp_right
  have hq : Function.Surjective (U.mkQ.comp (restrictRows I)) :=
    U.mkQ_surjective.comp hs
  have hdim := (U.mkQ.comp (restrictRows I)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq, finrank_top, LinearMap.ker_comp, Submodule.ker_mkQ,
    finrank_pi, Fintype.card_fin] at hdim
  have hU := U.finrank_quotient_add_finrank
  rw [finrank_pi, Fintype.card_coe] at hU
  omega

theorem active_restrictRows (I : Finset (Fin m)) (U : Submodule ℝ (I → ℝ)) :
    active (U.comap (restrictRows I)) ⊆ I := by
  intro i hi
  by_contra hn
  apply mem_active.mp hi
  rw [Submodule.mem_comap]
  have he : restrictRows I (Pi.single i 1) = 0 := by
    ext j
    exact Pi.single_eq_of_ne (show j.val ≠ i from fun h => hn (h ▸ j.property)) 1
  rw [he]
  exact U.zero_mem

/-- A grid-supported local defect produces an occurring closed space. -/
theorem supported_of_rowLocal (hl : 0 < l) (hg : ∀ j, grid D (x j))
    (hs : k*s ≤ S) (h : rowLocal k s x) :
    ∃ U : Supported D m S, occurs U.val x ∧ finrank ℝ U.val + k ≤ m := by
  obtain ⟨I, hI, hr⟩ := h
  let A := (realMat x).submatrix (fun i : ↥I => i.val) id
  let U := Submodule.span ℝ (Set.range A.col)
  let V := U.comap (restrictRows I)
  have hV : occurs V x := fun j =>
    Submodule.subset_span (show restrictRows I (wordVec (x j)) ∈ Set.range A.col from ⟨j, rfl⟩)
  refine ⟨⟨gridSpan D V, closed_gridSpan D V, ?_⟩, occurs_gridSpan hg hV, ?_⟩
  · rw [active_gridSpan (hg ⟨0, hl⟩) (hV _)]
    exact (card_le_card (active_restrictRows I U)).trans (hI.trans hs)
  · have hr' : finrank ℝ U + k ≤ I.card := by
      rw [show finrank ℝ U = A.rank from Matrix.finrank_span_range_col A]
      exact hr
    have hdim : finrank ℝ V + I.card = finrank ℝ U + m := restrictRows_dim I U
    have hle := Submodule.finrank_mono (gridSpan_le D V)
    change finrank ℝ (gridSpan D V) + k ≤ m
    omega

/-- Meeting the cutoff gives a witness. Every other local defect is
covered by the event on supported spaces below the cutoff. -/
theorem rowLocal_cases (hl : 0 < l) (hg : ∀ j, grid D (x j)) (hs : k*s ≤ S)
    (h : rowLocal k s x) : witnessed D B k x ∨ missed D B S x := by
  obtain ⟨U, ho, hdim⟩ := supported_of_rowLocal hl hg hs h
  rcases lt_or_ge (fair U.val) B with hf | hf
  · exact Or.inr ⟨U, hf, ho⟩
  · exact Or.inl ⟨OrderDual.toDual ⟨U.val, U.property.1, hdim, hf⟩, ho⟩

/-- Conversely an occurring witness imposes the full defect on its
active labels. -/
theorem witnessed_rowLocal
    (hs : ∀ m (V : Core.Space m), B ≤ fair V → (active V).card ≤ S)
    (hk : 0 < k) (hw : witnessed D B k x) : rowLocal k S x := by
  obtain ⟨w, h⟩ := hw
  obtain ⟨_, hd, hf⟩ := space_listed w
  let V := space w
  let I := active V
  let U := V.map (restrictRows I)
  refine ⟨I, (hs m V hf).trans (Nat.le_mul_of_pos_left S hk), ?_⟩
  have hle : U.comap (restrictRows I) ≤ V := by
    intro y hy
    obtain ⟨z, hz, he⟩ := Submodule.mem_comap.mp hy
    refine (mem_iff_of_active_eq (V := V) (x := z) ?_).mp hz
    exact fun i hi => congrFun he (⟨i, hi⟩ : I)
  have hdim := restrictRows_dim I U
  have hd' : finrank ℝ (U.comap (restrictRows I)) + k ≤ m :=
    (Nat.add_le_add_right (Submodule.finrank_mono hle) k).trans hd
  rw [← Matrix.finrank_span_range_col]
  refine (Nat.add_le_add_right (Submodule.finrank_mono (t := U) ?_) k).trans (by omega)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨wordVec (x j), h j, rfl⟩

end FiniteMath.Boundary.Expansion
end
