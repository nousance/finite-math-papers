module

public import Review.BallsCellsProof.Final

@[expose] public section

/-! Linear coordinates of the slice exist, and the Gaussian law does not depend on them. -/

noncomputable section
namespace BallsCell
open Finset MeasureTheory
open scoped Classical

variable {G ι R : Type} [Fintype G] [Fintype ι] [Fintype R]

theorem coordinates_exist (kd : ι → G) (A : R → ι → ℤ) :
    ∃ (f : ℕ) (e : (Fin f → ℝ) →ₗ[ℝ] (ι → ℝ)), Function.Injective e ∧ Set.range e = slice kd A := by
  let V : Submodule ℝ (ι → ℝ) :=
    { carrier := slice kd A
      add_mem' := by
        rintro u v ⟨h1, h2⟩ ⟨h3, h4⟩
        refine ⟨fun g => ?_, fun r => ?_⟩
        · simp only [Pi.add_apply, sum_add_distrib, h1, h3, add_zero]
        · simp only [Pi.add_apply, mul_add, sum_add_distrib, h2, h4, add_zero]
      zero_mem' := ⟨fun g => by simp, fun r => by simp⟩
      smul_mem' := by
        rintro c u ⟨h1, h2⟩
        refine ⟨fun g => ?_, fun r => ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h1, mul_zero]
        · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, h2, mul_zero] }
  let b := (Module.finBasis ℝ V).equivFun.symm
  refine ⟨Module.finrank ℝ V, V.subtype ∘ₗ (b : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] V), fun u v h => b.injective (Subtype.ext (show (b u : ι → ℝ) = b v from h)), ?_⟩
  ext w; constructor
  · rintro ⟨u, rfl⟩; exact (b u).2
  · intro hw; exact ⟨b.symm ⟨w, hw⟩, by change ((b (b.symm ⟨w, hw⟩) : V) : ι → ℝ) = w; rw [LinearEquiv.apply_symm_apply]⟩

theorem gaussian_free {n : ℝ} (hn : 0 < n) (M : ι → ℝ) {f f' : ℕ}
    {e : (Fin f → ℝ) →ₗ[ℝ] (ι → ℝ)} {e' : (Fin f' → ℝ) →ₗ[ℝ] (ι → ℝ)} (he : Function.Injective e) (he' : Function.Injective e')
    (h : Set.range e = Set.range e') {E : (ι → ℝ) → Prop} (hE : MeasurableSet {w | E w}) :
    gaussian n M e E = gaussian n M e' E := by
  have s0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  rw [gaussian_gs hn, gaussian_gs hn]
  refine gs_change _ (fun u v h => he (smul_right_injective _ s0 h)) (fun u v h => he' (smul_right_injective _ s0 h)) ?_ ?_
  · have : ∀ {f : ℕ} (e : (Fin f → ℝ) →ₗ[ℝ] (ι → ℝ)), Set.range (Real.sqrt n • e) = (fun w => Real.sqrt n • w) '' Set.range e := by
      intro f e; rw [← Set.range_comp]; rfl
    rw [this, this, h]
  · exact (measurable_const_smul (Real.sqrt n)⁻¹) hE

end BallsCell
