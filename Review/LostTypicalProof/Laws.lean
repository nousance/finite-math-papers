module

public import Review.LostTypicalProof.Cone
public import Review.LostTypesProof.Reports
public import Mathlib.Tactic

@[expose] public section

/-!
# When the integrals of finitely many functions identify a finite mixture
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical NNReal
namespace FiniteMath.LostTypical

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] [MeasurableSingletonClass K] {ι : Type*} [Fintype ι]

/-- The law with weight w i at the point x i. -/
def mix (x : ι → K) (w : ι → ℝ) : Measure K := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)

omit [TopologicalSpace K] [CompactSpace K] [OpensMeasurableSpace K] in
theorem mix_law (x : ι → K) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1) :
    IsProbabilityMeasure (mix x w) := by
  refine ⟨?_⟩
  simp only [mix, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (hw i).le, tw, ENNReal.ofReal_one]

theorem mix_integral (x : ι → K) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (f : C(K, ℝ)) :
    ∫ t, f t ∂mix x w = ∑ i, w i * f (x i) := by
  unfold mix
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i).le, smul_eq_mul]
  · intro i _
    exact (LostPrinciple.integrable f _).smul_measure ENNReal.ofReal_ne_top

/-- A nonnegative member that vanishes at the atoms only, and members that separate
the atoms linearly, identify the mixture. -/
theorem identified {A : Submodule ℝ C(K, ℝ)} (x : ι → K) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (tw : ∑ i, w i = 1) {F : C(K, ℝ)} (hF : F ∈ A) (pos : ∀ t, 0 ≤ F t)
    (zero : ∀ t, F t = 0 ↔ ∃ i, t = x i)
    (sep : ∀ i, ∃ g ∈ A, g (x i) = 1 ∧ ∀ j, x j ≠ x i → g (x j) = 0)
    {ν : Measure K} [IsProbabilityMeasure ν] (h : ∀ f ∈ A, ∫ t, f t ∂ν = ∫ t, f t ∂mix x w) :
    ν = mix x w := by
  have := mix_law x hw tw
  have z : ∫ t, F t ∂ν = 0 := by
    rw [h F hF, mix_integral x hw]
    exact Finset.sum_eq_zero fun i _ => by rw [(zero _).mpr ⟨i, rfl⟩, mul_zero]
  have cν : ∀ᵐ t ∂ν, t ∈ univ.image x := by
    have := (integral_eq_zero_iff_of_nonneg (fun t => pos t) (LostPrinciple.integrable F ν)).mp z
    filter_upwards [this] with t ht
    obtain ⟨i, rfl⟩ := (zero t).mp ht
    simp
  have cμ : ∀ᵐ t ∂mix x w, t ∈ univ.image x := by
    rw [ae_iff]
    simp only [mix, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp
  refine LostPrinciple.eq_of_atoms cν cμ fun t ht => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨g, hg, g1, g0⟩ := sep i
  have k (ρ : Measure K) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ univ.image x) :
      ∫ t, g t ∂ρ = ρ.real {x i} := by
    rw [LostPrinciple.integral_atoms hρ, Finset.sum_eq_single_of_mem _ ht, g1, mul_one]
    intro t ht' ne
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht'
    rw [g0 j ne, mul_zero]
  rw [← k ν cν, ← k _ cμ, h g hg]

/-- If no nonzero member restricted to C is nonnegative there and vanishes at all atoms, a
second law has the same integrals. -/
theorem confused {A : Submodule ℝ C(K, ℝ)} [FiniteDimensional ℝ A] (one : 1 ∈ A) (C : Set K)
    (x : ι → K) (hx : ∀ i, x i ∈ C) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1)
    (H : ∀ f ∈ A, (∀ t ∈ C, 0 ≤ f t) → (∀ i, f (x i) = 0) → ∀ t ∈ C, f t = 0)
    {z : K} (hz : z ∈ C) (nz : ∀ i, z ≠ x i) :
    ∃ ν : Measure K, IsProbabilityMeasure ν ∧ ν ≠ mix x w ∧
      ∀ f ∈ A, ∫ t, f t ∂ν = ∫ t, f t ∂mix x w := by
  let r : C(K, ℝ) →ₗ[ℝ] (C → ℝ) :=
    { toFun := fun f t => f t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨ε, hε, v, hv⟩ := second (V := A.map r) (fun i => ⟨x i, hx i⟩) w hw (by
    rintro _ ⟨f, hf, rfl⟩ h1 h2
    funext t
    exact H f hf (fun t ht => h1 ⟨t, ht⟩) h2 t t.2) ⟨z, hz⟩
  have hv' (f : C(K, ℝ)) (hf : f ∈ A) := hv (r f) ⟨f, hf, rfl⟩
  let y : Option v.support → K := fun o => o.elim z fun t => t.1.1
  let u : Option v.support → ℝ := fun o => o.elim ε fun t => v t.1
  have hu : ∀ o, 0 < u o := by
    rintro (_ | t)
    · exact hε
    · exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp t.2))
  have e (f : C(K, ℝ)) (hf : f ∈ A) : ∑ o, u o * f (y o) = ∑ i, w i * f (x i) := by
    rw [Fintype.sum_option]
    refine Eq.trans ?_ (hv' f hf).symm
    congr 1
    exact Finset.sum_coe_sort v.support fun t => (v t : ℝ) * f t.1
  have tu : ∑ o, u o = 1 := by simpa [tw] using e 1 one
  refine ⟨mix y u, mix_law y hu tu, fun k => ?_, fun f hf => ?_⟩
  · have h1 : mix x w {z} = 0 := by
      simp only [mix, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Ne.symm (nz i)]
    have h2 : mix y u {z} ≠ 0 := by
      simp only [mix, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
      intro h
      have := Finset.sum_eq_zero_iff.mp h none (Finset.mem_univ _)
      simp [y, u, hε.not_ge] at this
    exact h2 (k ▸ h1)
  · rw [mix_integral y hu, mix_integral x hw, e f hf]

end FiniteMath.LostTypical
