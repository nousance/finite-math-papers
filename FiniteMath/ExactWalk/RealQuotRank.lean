module

public import FiniteMath.ExactWalk.Partition

@[expose] public section

/-!
# Coordinates after discarding a subspace

We compute the rank lost by any subspace under a linear map, then
take coordinates on the image of the original column space in the
quotient by the residual columns.
-/

noncomputable section
namespace LazyWalk.Exact
open Finset Matrix
open scoped Classical

variable {V Z : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z]

lemma image_dimension (H : Submodule ℚ V) (L : V →ₗ[ℚ] Z) :
    Module.finrank ℚ (H.map L) + Module.finrank ℚ (H ⊓ LinearMap.ker L : Submodule ℚ V)
      = Module.finrank ℚ H := by
  let f := L.domRestrict H
  have he : (LinearMap.ker f).map H.subtype = H ⊓ LinearMap.ker L := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hx⟩,hy,rfl⟩
  rw [← he, Submodule.finrank_map_subtype_eq, ← LinearMap.range_domRestrict]
  exact f.finrank_range_add_finrank_ker

/-- On H the kernel is precisely U. We extend coordinates to the
ambient space so that an arbitrary affine right hand side is allowed. -/
theorem quotient_coordinates {H U : Submodule ℚ V} (hu : U ≤ H) :
    ∃ (t : ℕ) (L : V →ₗ[ℚ] (Fin t → ℚ)),
      t + Module.finrank ℚ U = Module.finrank ℚ H ∧ H ⊓ LinearMap.ker L = U := by
  let W := H.map U.mkQ
  let t := Module.finrank ℚ W
  let coords : W ≃ₗ[ℚ] (Fin t → ℚ) := (Module.finBasis ℚ W).equivFun
  obtain ⟨g,hg⟩ := coords.toLinearMap.exists_extend
  refine ⟨t,g.comp U.mkQ,?_,?_⟩
  · have h := image_dimension H U.mkQ
    rw [Submodule.ker_mkQ, inf_eq_right.mpr hu] at h
    exact h
  · ext x
    constructor
    · rintro ⟨hx,hkx⟩
      let y : W := ⟨U.mkQ x, x, hx, rfl⟩
      have hy : coords y = 0 := by
        change coords.toLinearMap y = 0
        rw [← hg]
        exact hkx
      have hz : y = 0 := coords.injective (hy.trans (map_zero _).symm)
      have hx' : x ∈ LinearMap.ker U.mkQ := congrArg Subtype.val hz
      rwa [Submodule.ker_mkQ] at hx'
    · intro hx
      refine ⟨hu hx,?_⟩
      have h : U.mkQ x = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact hx
      change g (U.mkQ x) = 0
      rw [h, map_zero]

section Columns

variable {I N : Type} [Fintype N] {k r n : ℕ}

/-- The first visible block still spans after projection. The second
loses at most the dimension of the discarded span. -/
theorem projected_dimensions (A : Matrix N I ℚ) (e : Split I k r n)
    (hk : A.rank = k)
    (hE : LinearIndependent ℚ (fun i : Fin k => A.col (index e (.inl i))))
    (hF : LinearIndependent ℚ (fun i : Fin r => A.col (index e (.inr i)))) :
    ∃ (t : ℕ) (L : (N → ℚ) →ₗ[ℚ] (Fin t → ℚ)),
      t + (residual A e).rank = k ∧
      Submodule.span ℚ (Set.range (residual A e).col) ≤ LinearMap.ker L ∧
      Submodule.span ℚ (Set.range (fun i : Fin k => L (A.col (index e (.inl i))))) = ⊤ ∧
      r ≤ Module.finrank ℚ (Submodule.span ℚ
        (Set.range (fun i : Fin r => L (A.col (index e (.inr i)))))) + (residual A e).rank := by
  let H := Submodule.span ℚ (Set.range A.col)
  let U := Submodule.span ℚ (Set.range (residual A e).col)
  let E := fun i : Fin k => A.col (index e (.inl i))
  let F := fun i : Fin r => A.col (index e (.inr i))
  let D := Submodule.span ℚ (Set.range F)
  have hU : U ≤ H := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨rest e i,rfl⟩
  have hD : D ≤ H := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨index e (.inr i),rfl⟩
  have hdim : Module.finrank ℚ H = k := A.finrank_span_range_col.symm.trans hk
  have hE' : Submodule.span ℚ (Set.range E) = H := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨index e (.inl i),rfl⟩
    · exact (finrank_span_eq_card hE).trans ((Fintype.card_fin k).trans hdim.symm)
  obtain ⟨t,L,ht,hker⟩ := quotient_coordinates hU
  have hrank : (residual A e).rank = Module.finrank ℚ U :=
    (residual A e).finrank_span_range_col
  refine ⟨t,L,?_,?_,?_,?_⟩
  · rw [hrank,ht,hdim]
  · exact le_trans hker.ge inf_le_right
  · change Submodule.span ℚ (Set.range (L ∘ E)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hE']
    have him := image_dimension H L
    rw [hker] at him
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
    exact Nat.add_right_cancel (him.trans ht.symm)
  · change r ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (L ∘ F))) + _
    rw [Set.range_comp, ← Submodule.map_span, hrank]
    have hi : D ⊓ LinearMap.ker L ≤ U := hker ▸ inf_le_inf hD le_rfl
    have hd : Module.finrank ℚ D = r :=
      (finrank_span_eq_card hF).trans (Fintype.card_fin r)
    exact (hd.symm.trans (image_dimension D L).symm).le.trans
      (Nat.add_le_add_left (Submodule.finrank_mono hi) _)

end Columns

end LazyWalk.Exact
