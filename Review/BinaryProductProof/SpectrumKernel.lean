module

public import Review.BinaryProductProof.SpectrumCode

@[expose] public section

/-! # Restriction to the ordinary rows and one exceptional row

If E is an inclusion-minimal rank-lowering deletion, retaining any
one member of E makes restriction injective on the column span.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Module
open scoped Classical

variable {I J : Type} [Fintype I] {E : Finset I} {A : Matrix I J ℝ} {z : I}

/-- A column-span vector supported on E is determined by its value at
any one of the exceptional rows. -/
lemma Minimal.determined (m : Minimal A E) (hz : z ∈ E) {f : I → ℝ}
    (mem : f ∈ Submodule.span ℝ (Set.range A.col))
    (off : ∀ i ∉ E, f i = 0) (zero : f z = 0) : f = 0 := by
  let F := E.erase z
  let V := Submodule.span ℝ (Set.range A.col)
  let L := (restrict Fᶜ).domRestrict V
  have full : A.rank ≤ (remaining A F).rank := le_of_not_gt (m.2 F (erase_ssubset hz))
  have image : LinearMap.range L = Submodule.span ℝ (Set.range (remaining A F).col) := by
    unfold L V
    rw [LinearMap.range_domRestrict, Submodule.map_span, ← Set.range_comp]
    rfl
  have null := L.finrank_range_add_finrank_ker
  rw [image, Matrix.finrank_span_range_col, show finrank ℝ V = A.rank from
    A.finrank_span_range_col] at null
  have ker : LinearMap.ker L = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have killed : (⟨f, mem⟩ : V) ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    funext i
    change f i.val = 0
    by_cases hi : i.val = z
    · rw [hi, zero]
    · exact off _ (fun h => mem_compl.mp i.property (mem_erase.mpr ⟨hi, h⟩))
  rw [ker, Submodule.mem_bot] at killed
  exact congrArg Subtype.val killed

end SignProjection.Spectrum
end
