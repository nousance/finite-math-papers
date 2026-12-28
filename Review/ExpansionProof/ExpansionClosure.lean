module

public import Review.ExpansionProof.ExpansionIdeal
public import Review.ExpansionProof.PlaceSupport

@[expose] public section

/-! # Grid closure and restriction to active labels -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Module Finset
open scoped Classical

open Core

variable {D : Bool} {m l s : ℕ} {r p b : ℝ} {V : Space m}

/-- Closure retains every word carrying nonzero probability under the law. -/
theorem actual_gridSpan (hD : D = true ∨ r = 0) (V : Space m) :
    actual r p b (gridSpan D V) = actual r p b V := by
  refine sum_congr rfl fun y _ => ?_
  by_cases h : colMass r p b y = 0
  · simp [h]
  have hg : grid D y := by
    rcases hD with hD | hD
    · exact Or.inl hD
    right
    intro i hi
    exact h (prod_eq_zero (mem_univ i) (by simp [hi, hD]))
  have he : wordVec y ∈ gridSpan D V ↔ wordVec y ∈ V :=
    ⟨fun hy => gridSpan_le _ _ hy, mem_gridSpan hg⟩
  simp only [he]

/-- The space spanned by the observed columns is closed on their grid. -/
theorem closed_col_span {x : Sample m l} (hg : ∀ j, grid D (x j)) :
    closed D (Submodule.span ℝ (Set.range (realMat x).col)) := by
  refine le_antisymm (gridSpan_le _ _) (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact mem_gridSpan (hg j) (Submodule.subset_span ⟨j, rfl⟩)

namespace Place

variable {I : Finset (Fin m)} (h : I.card = s) {U W : Space s}

theorem inflate_mono (hle : U ≤ W) : inflate h U ≤ inflate h W :=
  fun _ hx => (mem_inflate h W).mpr (hle ((mem_inflate h U).mp hx))

theorem inflate_le_iff : inflate h U ≤ inflate h W ↔ U ≤ W := by
  refine ⟨fun hs => ?_, inflate_mono h⟩
  have hl : shrink h (inflate h U) ≤ shrink h (inflate h W) := Submodule.map_mono hs
  rwa [shrink_inflate, shrink_inflate] at hl

theorem active_inflate_subset (U : Space s) : active (inflate h U) ⊆ I := by
  intro i hi
  obtain ⟨j, rfl⟩ := (labels h).surjective i
  cases j with
  | inl j => exact labels_inl h j
  | inr j =>
    rw [inflate, active_inr] at hi
    simp at hi

/-- Projecting a grid-generated space preserves generation by the grid. -/
theorem closed_shrink_grid (hc : closed D V) : closed D (shrink h V) := by
  refine le_antisymm (gridSpan_le _ _) ?_
  have he : shrink h (gridSpan D V) = shrink h V := by rw [hc]
  nth_rw 1 [← he]
  unfold shrink left
  rw [gridSpan, Submodule.map_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, ⟨y, ⟨hy, hv⟩, rfl⟩, rfl⟩
  let z := fun i => y (labels h (.inl i))
  have hz : grid D z := hy.imp_right (fun h' i => h' (labels h (.inl i)))
  exact mem_gridSpan hz ⟨wordVec y, hv, rfl⟩

private theorem grid_lift {y : Word s} (hy : grid D y) :
    ∃ z : Word m, grid D z ∧ projLeft (labels h) (wordVec z) = wordVec y := by
  let z : Word m := fun i => Sum.elim y (fun _ => 1) ((labels h).symm i)
  refine ⟨z, ?_, ?_⟩
  · rcases hy with hy | hy
    · exact Or.inl hy
    right
    intro i
    obtain ⟨j, rfl⟩ := (labels h).surjective i
    cases j with
    | inl j => simpa [z] using hy j
    | inr j => simp [z]
  · ext j
    simp [wordVec, vector, z]

/-- Appending unconstrained labels preserves closure whenever an accepted
sign exists. The positive fair cutoff guarantees this hypothesis. -/
theorem closed_inflate_grid (hc : closed D U) (hu : (accepted U).Nonempty) :
    closed D (inflate h U) := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨z, hz, he⟩ := grid_lift h (grid_asWord D x)
  have hv : wordVec z ∈ inflate h U := by
    rw [mem_inflate, he, show wordVec (asWord x) = signs x from asWord_value x]
    exact mem_accepted.mp hx
  have ha : active (gridSpan D (inflate h U)) ⊆ I := by
    rw [active_gridSpan hz hv]
    exact active_inflate_subset h U
  refine le_antisymm (gridSpan_le _ _) ?_
  rw [← inflate_shrink h _ ha, inflate_le_iff]
  nth_rw 1 [← hc]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y, ⟨hy, hU⟩, rfl⟩
  obtain ⟨v, hvg, hve⟩ := grid_lift h hy
  exact ⟨wordVec v, mem_gridSpan hvg ((mem_inflate h U).mpr (hve.symm ▸ hU)), hve⟩

/-- Unconstrained labels integrate to one under any normalized entry law. -/
theorem actual_inflate (hlaw : r+p+b = 1) (U : Space s) :
    actual r p b (inflate h U) = actual r p b U := by
  let e : Fin s ↪ Fin m := ⟨fun i => labels h (.inl i),
    (labels h).injective.comp Sum.inl_injective⟩
  have he : (∑ y : Word m, colMass r p b y * if wordVec (y ∘ e) ∈ U then 1 else 0) =
      ∑ z : Word s, colMass r p b z * if wordVec z ∈ U then 1 else 0 :=
    NearFair.Analytic.expect_piW_embedding (fun _ : Fin m => ![r, p, b])
      (fun _ => entryMass_sum hlaw) e (fun z => if wordVec z ∈ U then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at he
  simp only [actual, mem_inflate]
  exact he

end Place

end FiniteMath.Boundary.Expansion
end
