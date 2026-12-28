module

public import Review.LostStableProof.Nearest

@[expose] public section

/-!
# Stability for a mixture with at most h types against any mixture
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace LostTypes
open LostStable

variable {ι : Type*} [Fintype ι]

/-- Coupling through nearest atoms. A plan π from the atoms of μ to the masses that ν has near
the atoms, and a bound R for the distance to the nearest atom. -/
theorem wasserstein_near {G : Subgroup (Equiv.Perm ι)} [MeasurableSingletonClass (Types G)]
    {μ ν : Measure (Types G)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Finset (Types G)} (hμ : ∀ᵐ x ∂μ, x ∈ S) {near : Types G → Types G}
    (near_mem : ∀ y, near y ∈ S) (meas : ∀ A : Set (Types G), MeasurableSet (near ⁻¹' A))
    {R : C(Types G, ℝ)} (hR : ∀ y, typeDist G (near y) y ≤ R y)
    {π : Types G → Types G → ℝ}
    (plan : Plan S (fun x => μ.real {x}) (fun x => ν.real (near ⁻¹' {x})) π) :
    wasserstein G μ ν ≤
      ENNReal.ofReal (∑ x ∈ S, ∑ y ∈ S, π x y * typeDist G x y + ∫ y, R y ∂ν) := by
  let cell (a : Types G) : Set (Types G) := near ⁻¹' {a}
  let w (z : Types G × Types G) : ℝ := π z.1 z.2 / ν.real (cell z.2)
  have w0 (z) : 0 ≤ w z := div_nonneg (plan.nonneg _ _) measureReal_nonneg
  let ρ : Measure (Types G × Types G) := ∑ z ∈ S ×ˢ S,
    ENNReal.ofReal (w z) • (ν.restrict (cell z.2)).map fun y => (z.1, y)
  have R0 (y) : 0 ≤ R y := (typeDist_nonneg _ _).trans (hR y)
  -- the weights of one column
  have col {a : Types G} (ha : a ∈ S) : (∑ x ∈ S, w (x, a)) * ν.real (cell a) = ν.real (cell a) := by
    simp only [w]
    rw [← Finset.sum_div, plan.right a ha]
    by_cases h : ν.real (cell a) = 0
    · rw [h, mul_zero]
    · change ν.real (cell a) / ν.real (cell a) * ν.real (cell a) = _
      rw [div_self h, one_mul]
  have cellw {x a : Types G} (hx : x ∈ S) (ha : a ∈ S) : w (x, a) * ν.real (cell a) = π x a := by
    simp only [w]
    by_cases h : ν.real (cell a) = 0
    · have : π x a = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => plan.nonneg x a).mp
          ((plan.right a ha).trans h) x hx
        exact this
      rw [this, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ h
  have pair (x : Types G) : Measurable fun y : Types G => (x, y) := measurable_const.prodMk measurable_id
  have m1 : ρ.map Prod.fst = μ := by
    have app (A : Set (Types G)) (hA : MeasurableSet A) : ρ.map Prod.fst A =
        ∑ z ∈ S ×ˢ S, ENNReal.ofReal (w z) * (A.indicator 1 z.1 * ν (cell z.2)) := by
      rw [Measure.map_apply measurable_fst hA]
      simp only [ρ, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Measure.map_apply (pair _) (measurable_fst hA)]
      congr 1
      by_cases h : z.1 ∈ A
      · have : (fun y : Types G => (z.1, y)) ⁻¹' (Prod.fst ⁻¹' A) = Set.univ := by
          ext y; simp [h]
        rw [this, Measure.restrict_apply_univ, Set.indicator_of_mem h, Pi.one_apply, one_mul]
      · have : (fun y : Types G => (z.1, y)) ⁻¹' (Prod.fst ⁻¹' A) = ∅ := by
          ext y; simp [h]
        rw [this, measure_empty, Set.indicator_of_notMem h, zero_mul]
    have single (x) (hx : x ∈ S) : ρ.map Prod.fst {x} = μ {x} := by
      rw [app _ (measurableSet_singleton _), ← ENNReal.ofReal_toReal (measure_ne_top μ {x})]
      change _ = ENNReal.ofReal (μ.real {x})
      rw [← plan.left x hx, ENNReal.ofReal_sum_of_nonneg fun y _ => plan.nonneg _ _,
        Finset.sum_product, Finset.sum_eq_single x (fun y _ hy => by simp [hy])
          (fun h => absurd hx h)]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply, one_mul, ← cellw hx ha,
        ENNReal.ofReal_mul (w0 _), Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have ae : ∀ᵐ x ∂ρ.map Prod.fst, x ∈ S := by
      rw [ae_iff]
      change ρ.map Prod.fst ((S : Set (Types G))ᶜ) = 0
      rw [app _ (Finset.measurableSet S).compl]
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [Set.indicator_of_notMem (by simpa using (Finset.mem_product.mp hz).1), zero_mul, mul_zero]
    have : IsFiniteMeasure (ρ.map Prod.fst) := by
      refine ⟨?_⟩
      rw [app _ MeasurableSet.univ]
      exact ENNReal.sum_lt_top.mpr fun z _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by simp)
    exact LostPrinciple.eq_of_atoms ae hμ fun x hx => by
      rw [Measure.real, single x hx]; rfl
  have m2 : ρ.map Prod.snd = ν := by
    ext A hA
    rw [Measure.map_apply measurable_snd hA]
    simp only [ρ, sum_apply, smul_apply, smul_eq_mul]
    have e (z : Types G × Types G) : ((ν.restrict (cell z.2)).map fun y => (z.1, y))
        (Prod.snd ⁻¹' A) = ν (A ∩ cell z.2) := by
      rw [Measure.map_apply (pair _) (measurable_snd hA)]
      exact Measure.restrict_apply hA
    simp only [e]
    rw [Finset.sum_product_right]
    have c (a) (ha : a ∈ S) : ∑ x ∈ S, ENNReal.ofReal (w (x, a)) * ν (A ∩ cell a) = ν (A ∩ cell a) := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun x _ => w0 _]
      by_cases h : ν.real (cell a) = 0
      · have : ν (A ∩ cell a) = 0 := measure_mono_null Set.inter_subset_right
          ((measureReal_eq_zero_iff).mp h)
        rw [this, mul_zero]
      · have := col ha
        rw [mul_eq_right₀ h] at this
        rw [this, ENNReal.ofReal_one, one_mul]
    rw [Finset.sum_congr rfl c, ← measure_biUnion_finset]
    · congr 1
      ext y
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      exact ⟨fun ⟨a, _, h, _⟩ => h, fun h => ⟨near y, near_mem y, h, rfl⟩⟩
    · intro a _ a' _ h
      refine Set.disjoint_left.mpr fun y hy hy' => h ?_
      exact (hy.2 : near y = a).symm.trans hy'.2
    · exact fun a _ => hA.inter (meas _)
  refine (iInf₂_le ρ ⟨m1, m2⟩).trans ?_
  have part (z : Types G × Types G) : ∫⁻ q, ENNReal.ofReal (typeDist G q.1 q.2)
        ∂((ν.restrict (cell z.2)).map fun y => (z.1, y)) ≤
      ENNReal.ofReal (typeDist G z.1 z.2 * ν.real (cell z.2) + ∫ y in cell z.2, R y ∂ν) := by
    refine (lintegral_map_le _ (pair _).aemeasurable).trans ?_
    calc _ ≤ ∫⁻ y in cell z.2, ENNReal.ofReal (typeDist G z.1 z.2 + R y) ∂ν := by
          refine setLIntegral_mono' (meas _) fun y hy => ENNReal.ofReal_le_ofReal ?_
          have : near y = z.2 := hy
          refine (typeDist_triangle z.1 z.2 y).trans (add_le_add_right ?_ _)
          rw [← this]
          exact hR y
      _ = ENNReal.ofReal (∫ y in cell z.2, (typeDist G z.1 z.2 + R y) ∂ν) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (integrable_const _).add (LostPrinciple.integrable R _)
          · exact .of_forall fun y => add_nonneg (typeDist_nonneg _ _) (R0 y)
      _ = _ := by
          rw [integral_add (integrable_const _) (LostPrinciple.integrable R _), integral_const,
            smul_eq_mul, mul_comm]
          simp [Measure.real]
  have I0 (a) : 0 ≤ ∫ y in cell a, R y ∂ν := integral_nonneg R0
  calc _ = ∑ z ∈ S ×ˢ S, ENNReal.ofReal (w z) * ∫⁻ q, ENNReal.ofReal (typeDist G q.1 q.2)
        ∂((ν.restrict (cell z.2)).map fun y => (z.1, y)) := by
        simp only [ρ]
        rw [lintegral_finsetSum_measure]
        simp only [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∑ z ∈ S ×ˢ S, ENNReal.ofReal (w z * (typeDist G z.1 z.2 * ν.real (cell z.2) +
          ∫ y in cell z.2, R y ∂ν)) := Finset.sum_le_sum fun z _ => by
        rw [ENNReal.ofReal_mul (w0 z)]
        exact mul_le_mul_right (part z) _
    _ = ENNReal.ofReal (∑ z ∈ S ×ˢ S, w z * (typeDist G z.1 z.2 * ν.real (cell z.2) +
          ∫ y in cell z.2, R y ∂ν)) := (ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (w0 z)
            (add_nonneg (mul_nonneg (typeDist_nonneg _ _) measureReal_nonneg) (I0 _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
  simp only [mul_add]
  rw [Finset.sum_add_distrib]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun a ha => ?_
    rw [← cellw hx ha]
    ring
  · rw [Finset.sum_product_right]
    calc _ ≤ ∑ a ∈ S, ∫ y in cell a, R y ∂ν := Finset.sum_le_sum fun a ha => by
          change ∑ x ∈ S, w (x, a) * (∫ y in cell a, R y ∂ν) ≤ _
          rw [← Finset.sum_mul]
          by_cases h : ν.real (cell a) = 0
          · have : ν.restrict (cell a) = 0 := Measure.restrict_eq_zero.mpr
              ((measureReal_eq_zero_iff).mp h)
            simp [this]
          · have := col ha
            rw [mul_eq_right₀ h] at this
            rw [this, one_mul]
      _ = ∫ y, R y ∂ν := by
          rw [← integral_biUnion_finset S (fun a _ => meas _) ?_
            fun a _ => (LostPrinciple.integrable R ν).integrableOn]
          · have : (⋃ a ∈ S, cell a) = Set.univ := by
              ext y
              simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
              exact ⟨near y, near_mem y, rfl⟩
            rw [this, Measure.restrict_univ]
          · intro a _ a' _ h
            refine Set.disjoint_left.mpr fun y hy hy' => h ?_
            exact (hy : near y = a).symm.trans hy'

end LostTypes
