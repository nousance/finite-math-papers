module

public import Review.BallsCellsProof.Model

@[expose] public section

/-! Lattice points of a slice against a Gaussian density on it. -/

noncomputable section
namespace BallsCell
open Finset BallsNormal MeasureTheory
open scoped Classical ENNReal

variable {ι F : Type} [Fintype ι] [Fintype F]

/-- The quadratic form of the slice. -/
def quad (M : ι → ℝ) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) (u : F → ℝ) : ℝ := ∑ i, L u i ^ 2 / (2 * M i)

def dens (M : ι → ℝ) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) (u : F → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-quad M L u))

/-- The Gaussian mass of a set, before normalization. -/
def nu (M : ι → ℝ) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) (U : Set (F → ℝ)) : ℝ≥0∞ := ∫⁻ u in U, dens M L u

lemma cont (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) (i : ι) : Continuous fun u => L u i :=
  (continuous_apply i).comp (LinearMap.continuous_of_finiteDimensional L)

lemma quad_cont (M : ι → ℝ) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) : Continuous (quad M L) := by
  unfold quad
  exact continuous_finsetSum _ fun i _ => ((cont L i).pow 2).div_const _

lemma dens_meas (M : ι → ℝ) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) : Measurable (dens M L) :=
  (Real.continuous_exp.comp (quad_cont M L).neg).measurable.ennreal_ofReal

lemma quad_nonneg {M : ι → ℝ} (hM : ∀ i, 0 < M i) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) (u : F → ℝ) : 0 ≤ quad M L u :=
  sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by have := hM i; positivity)

lemma quad_one {M : ι → ℝ} (hM : ∀ i, 0 < M i) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) (u : F → ℝ) (i : ι) : L u i ^ 2 / (2 * M i) ≤ quad M L u :=
  single_le_sum (f := fun i => L u i ^ 2 / (2 * M i)) (fun i _ => div_nonneg (sq_nonneg _) (by have := hM i; positivity)) (mem_univ i)

lemma quad_half (M : ι → ℝ) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) (u : F → ℝ) : quad M L ((2 : ℝ)⁻¹ • u) = quad M L u / 4 := by
  unfold quad
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma nu_pos (M : ι → ℝ) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) : nu M L Set.univ ≠ 0 := by
  unfold nu
  rw [Measure.restrict_univ]
  have := lintegral_pos_iff_support (μ := (volume : Measure (F → ℝ))) (dens_meas M L)
  refine (this.2 ?_).ne'
  have : Function.support (dens M L) = Set.univ := by
    ext u; simp [dens, Real.exp_pos]
  rw [this]; exact Measure.measure_univ_pos.2 (NeZero.ne _)

lemma nu_finite {M : ι → ℝ} (hM : ∀ i, 0 < M i) {S : ℝ} (S0 : 0 < S) (hS : ∀ i, M i ≤ S) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ))
    {φ : F → ι} (hφ : ∀ u f, L u (φ f) = u f) : nu M L Set.univ ≠ ∞ := by
  have inj : Function.Injective φ := by
    intro f f' h
    by_contra hne
    have h1 := hφ (Pi.single f 1) f
    have h2 := hφ (Pi.single f 1) f'
    rw [h, h2] at h1; simp [hne, Ne.symm hne] at h1
  obtain ⟨J, hJ, hJ2, h⟩ := gauss_affine (((Real.sqrt S)⁻¹ : ℝ) • (LinearMap.id : (F → ℝ) →ₗ[ℝ] (F → ℝ))) (by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_ne_zero _ (inv_ne_zero (Real.sqrt_pos.2 S0).ne')) 0
  have h := h Set.univ MeasurableSet.univ
  have fin : J * gauss F Set.univ ≠ ∞ := by
    have : IsProbabilityMeasure (gauss F) := by unfold gauss; infer_instance
    rw [measure_univ, mul_one]; exact hJ2
  rw [← h] at fin
  refine ne_of_lt (lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 fin))
  unfold nu
  simp only [Set.mem_univ, Set.ofPred_true]
  refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : ∑ f, u f ^ 2 / (2 * S) ≤ quad M L u := by
    calc ∑ f, u f ^ 2 / (2 * S) ≤ ∑ f, L u (φ f) ^ 2 / (2 * M (φ f)) := by
          refine sum_le_sum fun f _ => ?_
          rw [hφ]; have := hM (φ f); have := hS (φ f); gcongr
      _ = ∑ i ∈ univ.image φ, L u i ^ 2 / (2 * M i) := (sum_image (f := fun i => L u i ^ 2 / (2 * M i)) (fun _ _ _ _ h => inj h)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => div_nonneg (sq_nonneg _) (by have := hM i; positivity)
  have h2 : (∑ A, (((((Real.sqrt S)⁻¹ : ℝ) • (LinearMap.id : (F → ℝ) →ₗ[ℝ] (F → ℝ))) u + 0) A) ^ 2) / 2 = ∑ f, u f ^ 2 / (2 * S) := by
    rw [sum_div]; refine sum_congr rfl fun f _ => ?_
    simp only [LinearMap.smul_apply, LinearMap.id_apply, add_zero, Pi.smul_apply, smul_eq_mul]
    rw [mul_pow, inv_pow, Real.sq_sqrt S0.le]; field_simp
  rw [neg_div, h2]; exact neg_le_neg h1

/-- Outside a box the mass is small. -/
lemma nu_out {M : ι → ℝ} (hM : ∀ i, 0 < M i) {S : ℝ} (hS : ∀ i, M i ≤ S) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    nu M L {u | ∃ i, r < |L u i|} ≤ ENNReal.ofReal (Real.exp (-(r ^ 2 / (4 * S))) * 2 ^ Fintype.card F) * nu M L Set.univ := by
  have hm : MeasurableSet {u : F → ℝ | ∃ i, r < |L u i|} := by
    rw [show {u : F → ℝ | ∃ i, r < |L u i|} = ⋃ i, {u | r < |L u i|} by ext; simp]
    exact MeasurableSet.iUnion fun i => (isOpen_lt continuous_const (cont L i).abs).measurableSet
  have h1 : nu M L {u | ∃ i, r < |L u i|} ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (-(r ^ 2 / (4 * S)))) * dens M L ((2 : ℝ)⁻¹ • u) := by
    refine (setLIntegral_mono' (g := fun u => ENNReal.ofReal (Real.exp (-(r ^ 2 / (4 * S)))) * dens M L ((2 : ℝ)⁻¹ • u)) hm fun u hu => ?_).trans
      (setLIntegral_le_lintegral _ _)
    obtain ⟨i, hi⟩ := hu
    unfold dens
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, quad_half]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have a1 := quad_one hM L u i
    have a2 := quad_nonneg hM L u
    have a3 : r ^ 2 / (2 * S) ≤ L u i ^ 2 / (2 * M i) := by
      have := hM i
      have := hS i
      have : r ^ 2 ≤ L u i ^ 2 := by rw [← sq_abs (L u i)]; gcongr
      gcongr
    have a4 : r ^ 2 / (4 * S) = r ^ 2 / (2 * S) / 2 := by ring
    linarith
  refine h1.trans ?_
  rw [lintegral_const_mul (f := fun u => dens M L ((2 : ℝ)⁻¹ • u)) _ ((dens_meas M L).comp (measurable_const_smul _))]
  have h2 : ∫⁻ u : F → ℝ, dens M L ((2 : ℝ)⁻¹ • u) = 2 ^ Fintype.card F * nu M L Set.univ := by
    rw [← lintegral_map (dens_meas M L) (measurable_const_smul _), Measure.map_addHaar_smul _ (by norm_num), lintegral_smul_measure]
    unfold nu; rw [Measure.restrict_univ, smul_eq_mul]
    congr 1
    rw [Module.finrank_fintype_fun_eq_card, inv_pow, inv_inv, abs_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [h2, ← mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by norm_num)]
  norm_num

lemma shift (M : ι → ℝ) (L : (F → ℝ) →ₗ[ℝ] (ι → ℝ)) (z : F → ℝ) {U : Set (F → ℝ)} (hU : MeasurableSet U) :
    ∫⁻ t in {t | t - z ∈ U}, dens M L (t - z) = nu M L U := by
  have hU2 : MeasurableSet {t : F → ℝ | t - z ∈ U} := (measurable_id.sub_const z) hU
  unfold nu
  rw [← lintegral_indicator hU2, ← lintegral_indicator hU, ← lintegral_sub_right_eq_self (U.indicator (dens M L)) z]
  rfl

end BallsCell
