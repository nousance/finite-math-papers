module

public import Review.BallsCellsProof.Law

@[expose] public section

/-! The Gaussian law on the slice does not depend on the linear coordinates. -/

noncomputable section
namespace BallsCell
open Finset BallsNormal MeasureTheory
open scoped Classical ENNReal

variable {ι F F' : Type} [Fintype ι] [Fintype F] [Fintype F']

lemma dens_comp (M : ι → ℝ) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) (T : (F' → ℝ) →ₗ[ℝ] (F → ℝ)) (u : F' → ℝ) :
    dens M (L ∘ₗ T) u = dens M L (T u) := rfl

/-- Linear coordinates with the same range give the same law. -/
theorem gs_change (M : ι → ℝ) {L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)} {L' : (F' → ℝ) →ₗ[ℝ] (ι → ℝ)} (hL : Function.Injective L)
    (hL' : Function.Injective L') (hr : Set.range L = Set.range L') {U : Set (ι → ℝ)} (hU : MeasurableSet U) :
    gs M L U = gs M L' U := by
  have r1 : LinearMap.range L = LinearMap.range L' := SetLike.coe_injective (by rw [LinearMap.coe_range, LinearMap.coe_range]; exact hr)
  let e : (F' → ℝ) ≃ₗ[ℝ] (F → ℝ) :=
    ((LinearEquiv.ofInjective L' hL').trans (LinearEquiv.ofEq _ _ r1.symm)).trans (LinearEquiv.ofInjective L hL).symm
  have he : ∀ u, L (e u) = L' u := by
    intro u
    have := congrArg Subtype.val ((LinearEquiv.ofInjective L hL).apply_symm_apply (((LinearEquiv.ofInjective L' hL').trans (LinearEquiv.ofEq _ _ r1.symm)) u))
    exact this
  have hF : Fintype.card F' = Fintype.card F := by
    have := e.finrank_eq
    simpa [Module.finrank_fintype_fun_eq_card] using this
  let σ : F' ≃ F := Fintype.equivOfCardEq hF
  -- a measure preserving relabeling of the coordinates
  let p := MeasurableEquiv.piCongrLeft (fun _ : F => ℝ) σ
  have pm : MeasurePreserving p volume volume := volume_measurePreserving_piCongrLeft (fun _ : F => ℝ) σ
  let pl : (F' → ℝ) ≃ₗ[ℝ] (F → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ σ.symm
  have hp : ∀ u, p u = pl u := by
    intro u; funext f
    obtain ⟨f', rfl⟩ := σ.surjective f
    change (Equiv.piCongrLeft (fun _ : F => ℝ) σ) u (σ f') = u (σ.symm (σ f'))
    rw [Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
  let T : (F → ℝ) ≃ₗ[ℝ] (F → ℝ) := pl.symm.trans e
  have hT : ∀ u, T (p u) = e u := by intro u; change e (pl.symm (p u)) = _; rw [hp, LinearEquiv.symm_apply_apply]
  have hdet : LinearMap.det (T : (F → ℝ) →ₗ[ℝ] (F → ℝ)) ≠ 0 := T.isUnit_det'.ne_zero
  have hLm : Measurable fun u : F → ℝ => L u := (LinearMap.continuous_of_finiteDimensional L).measurable
  have key : ∀ W : Set (ι → ℝ), MeasurableSet W → nu M L' {u | L' u ∈ W} =
      ENNReal.ofReal |(LinearMap.det (T : (F → ℝ) →ₗ[ℝ] (F → ℝ)))⁻¹| * nu M L {u | L u ∈ W} := by
    intro W hW
    have hS : MeasurableSet {u : F → ℝ | L u ∈ W} := hLm hW
    have hS' : MeasurableSet {u : F' → ℝ | L' u ∈ W} := (LinearMap.continuous_of_finiteDimensional L').measurable hW
    obtain ⟨g, hg⟩ : ∃ g : (F → ℝ) → ℝ≥0∞, g = {u : F → ℝ | L u ∈ W}.indicator (dens M L) := ⟨_, rfl⟩
    have gm : Measurable g := by rw [hg]; exact (dens_meas M L).indicator hS
    have Tm : Measurable (T : (F → ℝ) → (F → ℝ)) := (LinearMap.continuous_of_finiteDimensional (T : (F → ℝ) →ₗ[ℝ] (F → ℝ))).measurable
    have e1 : nu M L' {u | L' u ∈ W} = ∫⁻ u, g (T (p u)) := by
      unfold nu; rw [← lintegral_indicator hS']
      refine lintegral_congr fun u => ?_
      rw [hT, hg]
      unfold Set.indicator
      simp only [Set.mem_ofPred_eq, he]
      unfold dens quad; simp only [he]
    have e2 : ∫⁻ u, g (T (p u)) = ∫⁻ u, g (T u) := pm.lintegral_comp (gm.comp Tm)
    have e3 : ∫⁻ u, g (T u) = ENNReal.ofReal |(LinearMap.det (T : (F → ℝ) →ₗ[ℝ] (F → ℝ)))⁻¹| * ∫⁻ u, g u := by
      have := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (F → ℝ))) hdet
      rw [← lintegral_map gm Tm]
      change ∫⁻ a, g a ∂(Measure.map (T : (F → ℝ) →ₗ[ℝ] (F → ℝ)) volume) = _
      rw [this, lintegral_smul_measure, smul_eq_mul]
    rw [e1, e2, e3, hg, lintegral_indicator hS]; rfl
  unfold gs
  have k1 := key U hU
  have k2 := key Set.univ MeasurableSet.univ
  simp only [Set.mem_univ, Set.ofPred_true] at k2
  rw [k1, k2, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_div_mul_left]
  rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  exact abs_ne_zero.2 (inv_ne_zero hdet)

end BallsCell
