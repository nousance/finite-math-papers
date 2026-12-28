module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.Module

@[expose] public section

/-!
# Integral coordinates for rational columns

A basis of the integer span of the columns gives a matrix whose columns
generate the full integer lattice. This preserves all rational relations.
In particular, the columns still span after reduction modulo two.
-/

noncomputable section
namespace LazyWalk

open Matrix Submodule

/-- The integer generators still span after componentwise reduction. -/
theorem span_mod_two_of_span_int {I J : Type} (a : I → J → ℤ)
    (ha : span ℤ (Set.range a) = ⊤) :
    span (ZMod 2) (Set.range (fun i j => (a i j : ZMod 2))) = ⊤ := by
  let red : (J → ℤ) →ₗ[ℤ] (J → ZMod 2) :=
    { toFun := fun v j => (v j : ZMod 2)
      map_add' := by intro x y; ext j; simp
      map_smul' := by intro c x; ext j; simp [zsmul_eq_mul] }
  have hs : Function.Surjective red := by
    intro y
    refine ⟨fun j => (y j).val, ?_⟩
    funext j
    change (((y j).val : ℤ) : ZMod 2) = y j
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  apply span_eq_top_of_span_eq_top ℤ
  change span ℤ (Set.range (red ∘ a)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, ha, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hs

/-- Choose integral columns generating the full lattice, with exactly
the rational linear relations of the input. -/
theorem normalize_columns_rat {I N : Type} [Fintype I] (A : Matrix N I ℚ) :
    ∃ a : I → Fin A.rank → ℤ, span ℤ (Set.range a) = ⊤ ∧
      ∀ c : I → ℚ, (∑ i, c i • (fun j => (a i j : ℚ))) = 0 ↔ A.mulVec c = 0 := by
  let M := span ℤ (Set.range A.col)
  have hm (i) : A.col i ∈ M := Submodule.subset_span (Set.mem_range_self i)
  let v : I → M := fun i => ⟨A.col i, hm i⟩
  have hv : span ℤ (Set.range v) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff M hm).mpr rfl
  obtain ⟨k, b⟩ := Module.basisOfFiniteTypeTorsionFree hv
  let u := M.subtype ∘ b
  have hu : LinearIndependent ℚ u :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp (b.linearIndependent.map' _ M.ker_subtype)
  have hs : span ℤ (Set.range u) = M := by
    unfold u
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have hq : span ℚ (Set.range u) = span ℚ (Set.range A.col) := by
    rw [← span_span_of_tower ℤ ℚ (Set.range u), hs]
    exact span_span_of_tower ℤ ℚ (Set.range A.col)
  have hr : A.rank = k := by
    rw [← A.finrank_span_range_col, ← hq]
    have he := linearIndependent_iff_card_eq_finrank_span.mp hu
    rw [Fintype.card_fin] at he
    exact he.symm
  rw [hr]
  let a := b.equivFun.toLinearMap ∘ v
  refine ⟨a, ?_, ?_⟩
  · unfold a
    rw [Set.range_comp, ← Submodule.map_span, hv, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr b.equivFun.surjective
  · let L := Fintype.linearCombination ℚ u
    have hcol (i) : L (fun j => (a i j : ℚ)) = A.col i := by
      have h := congrArg M.subtype (b.sum_equivFun (v i))
      rw [map_sum] at h
      simp only [map_smul] at h
      simp only [L, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
      exact h
    intro c
    have hsum : L (∑ i, c i • (fun j => (a i j : ℚ))) = A.mulVec c := by
      rw [map_sum, Matrix.mulVec_eq_sum]
      simp only [map_smul, hcol, op_smul_eq_smul]
      rfl
    have hi : Function.Injective L := hu.fintypeLinearCombination_injective
    rw [← hsum, ← hi.eq_iff, map_zero]

/-- The two properties needed for the comparison of the walks. -/
theorem normalize_columns {I N : Type} [Fintype I] [Fintype N] (A : Matrix N I ℚ) :
    ∃ a : I → Fin A.rank → ℤ,
      span (ZMod 2) (Set.range (fun i j => (a i j : ZMod 2))) = ⊤ ∧
      ∀ c : I → ℤ, (∑ i, c i • a i) = 0 ↔ A.mulVec (fun i => (c i : ℚ)) = 0 := by
  obtain ⟨a, ha, h⟩ := normalize_columns_rat A
  refine ⟨a, span_mod_two_of_span_int a ha, ?_⟩
  intro c
  rw [← h]
  simp only [funext_iff, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ← Int.cast_mul, ← Int.cast_sum, Int.cast_eq_zero]

end LazyWalk
