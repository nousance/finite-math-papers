module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! # Sums over a lattice and Gaussian measure -/

noncomputable section
namespace BallsNormal
open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

variable {F : Type} [Fintype F]

/-- Independent standard normal variables. -/
def gauss (F : Type) [Fintype F] : Measure (F → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (gauss F) := by unfold gauss; infer_instance

def bell (x : F → ℝ) : ℝ := Real.exp (-(∑ A, x A ^ 2) / 2)

lemma bell_meas : Measurable (fun x : F → ℝ => ENNReal.ofReal (bell x)) := by
  unfold bell; fun_prop

lemma gauss_density : ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ∞ ∧ ∀ U : Set (F → ℝ), MeasurableSet U →
    gauss F U = κ * ∫⁻ x in U, ENNReal.ofReal (bell x) := by
  set κ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card F with hκ
  have κ0 : 0 < κ := by positivity
  refine ⟨ENNReal.ofReal κ, by simpa using κ0, ENNReal.ofReal_ne_top, fun U hU => ?_⟩
  have e : gauss F = volume.withDensity fun x => ENNReal.ofReal κ * ENNReal.ofReal (bell x) := by
    unfold gauss
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    have pd : ∀ x : F → ℝ, ENNReal.ofReal κ * ENNReal.ofReal (bell x) =
        ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
      intro x
      rw [← ENNReal.ofReal_mul κ0.le]
      congr 1
      simp only [gaussianPDFReal_def, prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [hκ, bell]
      congr 2
      rw [neg_div, sum_div, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    simp only [pd]
    rw [volume_pi, Measure.restrict_pi_pi]
    have int : Integrable (fun x : F → ℝ => ∏ i, gaussianPDFReal 0 1 (x i))
        (Measure.pi fun i => (volume : Measure ℝ).restrict (s i)) :=
      Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1)
        fun i => (integrable_gaussianPDFReal 0 1).restrict
    rw [← ofReal_integral_eq_lintegral_ofReal int
      (Filter.Eventually.of_forall fun x => prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)]
    rw [integral_fintype_prod_eq_prod (f := fun _ => gaussianPDFReal 0 1), ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
    exact prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero _).symm
  rw [e, withDensity_apply _ hU, lintegral_const_mul _ bell_meas]

/-- The Gaussian measure in affine coordinates. -/
lemma gauss_affine (T : (F → ℝ) →ₗ[ℝ] (F → ℝ)) (hT : LinearMap.det T ≠ 0) (b : F → ℝ) :
    ∃ J : ℝ≥0∞, J ≠ 0 ∧ J ≠ ∞ ∧ ∀ U : Set (F → ℝ), MeasurableSet U →
      ∫⁻ t in {t | T t + b ∈ U}, ENNReal.ofReal (bell (T t + b)) = J * gauss F U := by
  obtain ⟨κ, k0, k1, hκ⟩ := gauss_density (F := F)
  set C := ENNReal.ofReal |(LinearMap.det T)⁻¹| with hC
  have C0 : C ≠ 0 := by simpa [hC] using hT
  refine ⟨C * κ⁻¹, mul_ne_zero C0 (ENNReal.inv_ne_zero.2 k1),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 k0), fun U hU => ?_⟩
  have mT : Measurable T := (LinearMap.continuous_of_finiteDimensional T).measurable
  have mφ : Measurable fun t => T t + b := mT.add_const b
  have hmap : Measure.map (fun t => T t + b) volume = C • (volume : Measure (F → ℝ)) := by
    have : (fun t => T t + b) = (fun x => x + b) ∘ T := rfl
    rw [this, ← Measure.map_map (measurable_add_const b) mT, Real.map_linearMap_volume_pi_eq_smul_volume_pi hT,
      Measure.map_smul _ (measurable_add_const b).aemeasurable, map_add_right_eq_self]
  have h1 : ∫⁻ t in {t | T t + b ∈ U}, ENNReal.ofReal (bell (T t + b)) =
      ∫⁻ x in U, ENNReal.ofReal (bell x) ∂(Measure.map (fun t => T t + b) volume) :=
    (setLIntegral_map hU bell_meas mφ).symm
  rw [h1, hmap, Measure.restrict_smul, lintegral_smul_measure, hκ U hU, smul_eq_mul, mul_assoc,
    ← mul_assoc κ⁻¹, ENNReal.inv_mul_cancel k0 k1, one_mul]

/-! ## Unit cells -/

def cell (v : F → ℤ) : Set (F → ℝ) := {t | ∀ A, ⌊t A⌋ = v A}

lemma cell_eq (v : F → ℤ) : cell v = Set.pi Set.univ fun A => Set.Ico (v A : ℝ) (v A + 1) := by
  ext t; simp [cell, Int.floor_eq_iff]

lemma cell_meas (v : F → ℤ) : MeasurableSet (cell v) := by
  rw [cell_eq]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma cell_vol (v : F → ℤ) : volume (cell v) = 1 := by
  rw [cell_eq, Real.volume_pi_Ico]; simp

lemma cell_disj (V : Set (F → ℤ)) : V.PairwiseDisjoint cell := by
  intro v _ v' _ h
  refine Set.disjoint_left.2 fun t h1 h2 => h ?_
  funext A; exact (h1 A).symm.trans (h2 A)

lemma sum_le_integral (V : Finset (F → ℤ)) (f : (F → ℤ) → ℝ≥0∞) (h : (F → ℝ) → ℝ≥0∞) (U : Set (F → ℝ))
    (hf : ∀ v ∈ V, ∀ t ∈ cell v, t ∈ U ∧ f v ≤ h t) (hU : MeasurableSet U) :
    ∑ v ∈ V, f v ≤ ∫⁻ t in U, h t := by
  calc ∑ v ∈ V, f v = ∑ v ∈ V, ∫⁻ _t in cell v, f v := by
        refine sum_congr rfl fun v _ => ?_
        rw [setLIntegral_const, cell_vol, mul_one]
    _ ≤ ∑ v ∈ V, ∫⁻ t in cell v, h t :=
        sum_le_sum fun v hv => setLIntegral_mono' (cell_meas v) fun t ht => (hf v hv t ht).2
    _ = ∫⁻ t in ⋃ v ∈ V, cell v, h t :=
        (lintegral_biUnion_finset (cell_disj _) (fun v _ => cell_meas v) _).symm
    _ ≤ _ := lintegral_mono_set (Set.iUnion₂_subset fun v hv t ht => (hf v hv t ht).1)

lemma integral_le_sum (V : Finset (F → ℤ)) (f : (F → ℤ) → ℝ≥0∞) (h : (F → ℝ) → ℝ≥0∞) (U : Set (F → ℝ))
    (hU : MeasurableSet U)
    (hf : ∀ t ∈ U, (fun A => ⌊t A⌋) ∈ V ∧ h t ≤ f fun A => ⌊t A⌋) :
    ∫⁻ t in U, h t ≤ ∑ v ∈ V, f v := by
  have sub : U ⊆ ⋃ v ∈ V, (cell v ∩ U) := by
    intro t ht
    exact Set.mem_iUnion₂.2 ⟨_, (hf t ht).1, fun A => rfl, ht⟩
  calc _ ≤ ∫⁻ t in ⋃ v ∈ V, (cell v ∩ U), h t := lintegral_mono_set sub
    _ ≤ ∑ v ∈ V, ∫⁻ t in cell v ∩ U, h t :=
        (lintegral_biUnion_finset ((cell_disj _).mono fun v => Set.inter_subset_left)
          (fun v _ => (cell_meas v).inter hU) _).le
    _ ≤ ∑ v ∈ V, ∫⁻ _t in cell v ∩ U, f v := by
        refine sum_le_sum fun v _ => setLIntegral_mono' ((cell_meas v).inter hU) fun t ht => ?_
        have : (fun A => ⌊t A⌋) = v := funext ht.1
        rw [← this]; exact (hf t ht.2).2
    _ ≤ ∑ v ∈ V, f v := by
        refine sum_le_sum fun v _ => ?_
        rw [setLIntegral_const]
        calc _ ≤ f v * volume (cell v) := by gcongr; exact Set.inter_subset_left
          _ = _ := by rw [cell_vol, mul_one]

/-! ## Gaussian tails -/

lemma gauss_tail (r : ℝ) (r0 : 0 ≤ r) :
    (gauss F).real {x | ∃ A, r < |x A|} ≤ Fintype.card F * (2 * Real.exp (-(r ^ 2 / 2))) := by
  have one : (gaussianReal 0 1).real {x | r < |x|} ≤ 2 * Real.exp (-(r ^ 2 / 2)) := by
    have h1 := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun x => x) r r0
      (integrable_exp_mul_gaussianReal r)
    have h2 := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := fun x => x) (-r) (neg_nonpos.2 r0)
      (integrable_exp_mul_gaussianReal (-r))
    rw [mgf_fun_id_gaussianReal] at h1 h2
    have e1 : Real.exp (-r * r) * Real.exp (0 * r + ((1 : NNReal) : ℝ) * r ^ 2 / 2) = Real.exp (-(r ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have e2 : Real.exp (- -r * -r) * Real.exp (0 * -r + ((1 : NNReal) : ℝ) * (-r) ^ 2 / 2) = Real.exp (-(r ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    simp only at h1 h2
    rw [e1] at h1
    rw [e2] at h2
    have sub : {x : ℝ | r < |x|} ⊆ {x | r ≤ x} ∪ {x | x ≤ -r} := by
      intro x hx
      rcases lt_abs.1 (show r < |x| from hx) with h | h
      · exact Or.inl h.le
      · exact Or.inr (show x ≤ -r by linarith)
    calc _ ≤ (gaussianReal 0 1).real ({x | r ≤ x} ∪ {x | x ≤ -r}) := measureReal_mono sub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := by linarith
  have sub : {x : F → ℝ | ∃ A, r < |x A|} ⊆ ⋃ A ∈ (univ : Finset F), (Function.eval A) ⁻¹' {x : ℝ | r < |x|} := by
    rintro x ⟨A, h⟩
    exact Set.mem_iUnion₂.2 ⟨A, mem_univ _, h⟩
  have mS : MeasurableSet {x : ℝ | r < |x|} := (isOpen_lt continuous_const continuous_abs).measurableSet
  calc _ ≤ (gauss F).real (⋃ A ∈ (univ : Finset F), (Function.eval A) ⁻¹' {x : ℝ | r < |x|}) :=
        measureReal_mono sub (measure_ne_top _ _)
    _ ≤ ∑ A : F, (gauss F).real ((Function.eval A) ⁻¹' {x : ℝ | r < |x|}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _A : F, 2 * Real.exp (-(r ^ 2 / 2)) := by
        refine sum_le_sum fun A _ => le_trans (le_of_eq ?_) one
        exact (measurePreserving_eval (fun _ : F => gaussianReal 0 1) A).measureReal_preimage mS.nullMeasurableSet
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end BallsNormal
