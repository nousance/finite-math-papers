module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-! # Completing a square matrix to an invertible one, and Sylvester's rank inequality -/

noncomputable section
namespace FiniteMath.SymmFirst
open Matrix Module
open scoped Classical

variable {K : Type} [Field K]

/-- Sylvester's rank inequality. -/
theorem sylvester {a b c : Type} [Fintype a] [Fintype b] [Fintype c] (A : Matrix a b K)
    (B : Matrix b c K) : A.rank + B.rank ≤ (A * B).rank + Fintype.card b := by
  let W := LinearMap.range B.mulVecLin
  let f : W →ₗ[K] (a → K) := A.mulVecLin.domRestrict W
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [finrank_range_mulVecLin, finrank_fintype_fun_eq_card] at h2
  have h3 : finrank K W = B.rank := finrank_range_mulVecLin B
  have h4 : LinearMap.range f = LinearMap.range (A * B).mulVecLin := by
    rw [LinearMap.range_domRestrict, mulVecLin_mul, LinearMap.range_comp]
  rw [h4, finrank_range_mulVecLin, h3] at h1
  have h5 : finrank K (LinearMap.ker f) ≤ finrank K (LinearMap.ker A.mulVecLin) := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (W.subtype.comp (LinearMap.ker f).subtype).codRestrict (LinearMap.ker A.mulVecLin)
        (fun x => x.2)) ?_
    intro x y h
    have h' : x.1.1 = y.1.1 := congrArg (fun z : LinearMap.ker A.mulVecLin => z.1) h
    exact Subtype.ext (Subtype.ext h')
  omega

theorem complete {k : Type} [Fintype k] [DecidableEq k] (M : Matrix k k K) (ν : ℕ) (hν : M.rank + ν = Fintype.card k) :
    ∃ (P : Matrix k (Fin ν) K) (Q : Matrix (Fin ν) k K), IsUnit (fromBlocks M P Q 0).det := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range M.mulVecLin)
  have c1 : finrank K C = ν := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    rw [finrank_range_mulVecLin, finrank_fintype_fun_eq_card] at this; omega
  have c2 : finrank K (LinearMap.ker M.mulVecLin) = ν := by
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [finrank_range_mulVecLin, finrank_fintype_fun_eq_card] at this; omega
  let e : (Fin ν → K) ≃ₗ[K] C := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun, c1])
  let e' : LinearMap.ker M.mulVecLin ≃ₗ[K] (Fin ν → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun, c2])
  obtain ⟨π, hπ⟩ := (LinearMap.ker M.mulVecLin).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  let f : (Fin ν → K) →ₗ[K] (k → K) := C.subtype.comp e.toLinearMap
  let g : (k → K) →ₗ[K] (Fin ν → K) := e'.toLinearMap.comp π
  refine ⟨LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_⟩
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y hxy
  have h : (fromBlocks M (LinearMap.toMatrix' f) (LinearMap.toMatrix' g) 0) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, sub_eq_zero]; exact hxy
  obtain ⟨u, v, huv⟩ : ∃ u v, x - y = Sum.elim u v :=
    ⟨(x-y) ∘ Sum.inl, (x-y) ∘ Sum.inr, (Sum.elim_comp_inl_inr _).symm⟩
  rw [huv, fromBlocks_mulVec] at h
  have h1 : M *ᵥ u + f v = 0 := by
    have := congrArg (fun w => w ∘ Sum.inl) h
    simpa [LinearMap.toMatrix'_mulVec] using this
  have h2 : g u = 0 := by
    have := congrArg (fun w => w ∘ Sum.inr) h
    simpa [LinearMap.toMatrix'_mulVec] using this
  have h3 : f v = 0 := by
    have m1 : f v ∈ LinearMap.range M.mulVecLin :=
      ⟨-u, by rw [mulVecLin_apply, mulVec_neg]; exact (eq_neg_of_add_eq_zero_right h1).symm⟩
    exact Submodule.disjoint_def.1 hC.disjoint _ m1 (e v).2
  have hv : v = 0 := by
    have : e v = 0 := Subtype.ext h3
    exact e.map_eq_zero_iff.1 this
  rw [h3, add_zero] at h1
  have hu : u = 0 := by
    have h4 : π u = 0 := e'.map_eq_zero_iff.1 h2
    have h5 : π ((LinearMap.ker M.mulVecLin).subtype ⟨u, h1⟩) = ⟨u, h1⟩ :=
      LinearMap.congr_fun hπ ⟨u, h1⟩
    rw [Submodule.subtype_apply, h4] at h5
    exact (congrArg Subtype.val h5).symm
  rw [← sub_eq_zero, huv, hu, hv]
  ext (i | i) <;> rfl

end FiniteMath.SymmFirst
