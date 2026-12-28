module

public import Review.LostMoveProof.Combine
public import Review.LostStableProof.Final

@[expose] public section

/-!
# Short moves and separated sets
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostMove
open LostSample LostTypes LostRisk LostStable

variable {ι κ : Type*} [Fintype ι]

/-- A plan on a finite set as a coupling. -/
theorem coupling_of_plan {G : Subgroup (Equiv.Perm ι)} [MeasurableSingletonClass (Types G)]
    {μ ν : Measure (Types G)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Finset (Types G)} (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    {π : Types G → Types G → ℝ} (plan : Plan S (fun x => μ.real {x}) (fun x => ν.real {x}) π) :
    ∃ ρ : Measure (Types G × Types G), ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = ν ∧
      ∀ f : Types G × Types G → ℝ, (∀ z, 0 ≤ f z) → ∫⁻ z, ENNReal.ofReal (f z) ∂ρ =
        ENNReal.ofReal (∑ x ∈ S, ∑ y ∈ S, π x y * f (x, y)) := by
  let ρ : Measure (Types G × Types G) :=
    ∑ z ∈ S ×ˢ S, ENNReal.ofReal (π z.1 z.2) • Measure.dirac z
  have marg {ν : Measure (Types G)} [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ S)
      {f : Types G × Types G → Types G} (hf : Measurable f)
      (h : ∀ x ∈ S, ∑ z ∈ S ×ˢ S, π z.1 z.2 * (if f z = x then 1 else 0) = ν.real {x})
      (maps : ∀ z ∈ S ×ˢ S, f z ∈ S) : ρ.map f = ν := by
    have app (A : Set (Types G)) (hA : MeasurableSet A) : ρ.map f A =
        ∑ z ∈ S ×ˢ S, ENNReal.ofReal (π z.1 z.2) * A.indicator 1 (f z) := by
      rw [Measure.map_apply hf hA]
      simp only [ρ, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Measure.dirac_apply' _ (hf hA)]
      rfl
    have single (x) (hx : x ∈ S) : ρ.map f {x} = ν {x} := by
      rw [app _ (measurableSet_singleton _), ← ENNReal.ofReal_toReal (measure_ne_top ν {x})]
      change _ = ENNReal.ofReal (ν.real {x})
      rw [← h x hx, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun z _ => ?_
        by_cases k : f z = x <;> simp [k]
      · intro z _
        exact mul_nonneg (plan.nonneg _ _) (by split_ifs <;> simp)
    have ae : ∀ᵐ x ∂ρ.map f, x ∈ S := by
      rw [ae_iff]
      change ρ.map f ((S : Set (Types G))ᶜ) = 0
      rw [app _ (Finset.measurableSet S).compl]
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [Set.indicator_of_notMem (by simpa using maps z hz), mul_zero]
    have : IsFiniteMeasure (ρ.map f) := by
      refine ⟨?_⟩
      rw [app _ MeasurableSet.univ]
      exact ENNReal.sum_lt_top.mpr fun z _ => by simp [ENNReal.ofReal_lt_top]
    exact LostPrinciple.eq_of_atoms ae hν fun x hx => by
      rw [Measure.real, single x hx]; rfl
  refine ⟨ρ, ?_, ?_, fun f hf => ?_⟩
  · refine marg hμ measurable_fst (fun x hx => ?_) fun z hz => (Finset.mem_product.mp hz).1
    rw [Finset.sum_product, ← plan.left x hx]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd hx h)]
    simp
  · refine marg hν measurable_snd (fun x hx => ?_) fun z hz => (Finset.mem_product.mp hz).2
    rw [Finset.sum_product_right, ← plan.right x hx]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd hx h)]
    simp
  · simp only [ρ]
    rw [lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [← Finset.sum_product', ENNReal.ofReal_sum_of_nonneg fun z _ =>
      mul_nonneg (plan.nonneg _ _) (hf _)]
    exact Finset.sum_congr rfl fun z _ => (ENNReal.ofReal_mul (plan.nonneg _ _)).symm

/-- A coupling with few long moves and cheap short moves. -/
def goodCoupling {G : Subgroup (Equiv.Perm ι)} (n : ℕ) (μ ν : Measure (Types G)) (long cheap : ℝ) : Prop :=
  ∃ π : Measure (Types G × Types G), (π.map Prod.fst = μ ∧ π.map Prod.snd = ν) ∧
    ∫⁻ z, (if 1/√n < typeDist G z.1 z.2 then 1 else 0) ∂π ≤ ENNReal.ofReal long ∧
    ∫⁻ z, (if typeDist G z.1 z.2 ≤ 1/√n then ENNReal.ofReal (typeDist G z.1 z.2) else 0) ∂π ≤
      ENNReal.ofReal cheap

theorem disc_nonneg {G : Subgroup (Equiv.Perm ι)} (n : ℕ) (p q : Quotient (reportSetoid G n) → ℝ) :
    0 ≤ discrepancy G n p q :=
  Real.iSup_nonneg fun _ => mul_nonneg (by positivity) (Real.iSup_nonneg fun _ => abs_nonneg _)

theorem coupling_exists (c : ι → κ) (hb : 0 < LostLabels.largest c) {h E : ℕ} (hh : 1 ≤ h) (E0 : 0 < E)
    {C : ℝ} (C0 : 0 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (n : ℕ), LostLabels.largest c * (2*h-1) ≤ n →
    ∀ (μ ν : Measure (Types (LostLabels.renamings c))) (_ : IsProbabilityMeasure μ)
      (_ : IsProbabilityMeasure ν) (S : Finset (Types (LostLabels.renamings c))), S.card ≤ 2*h →
      (∀ᵐ x ∂μ, x ∈ S) → (∀ᵐ x ∂ν, x ∈ S) →
      (∀ A ⊆ S, ∀ s : ℝ, 0 < s → s ≤ 1 → (∀ a ∈ A, ∀ x ∈ S \ A, s ≤ short n a x) →
        |∑ a ∈ A, (μ.real {a} - ν.real {a})| ≤ C * discrepancy _ n (law μ n) (law ν n) / s^E) →
      goodCoupling n μ ν (C' * discrepancy _ n (law μ n) (law ν n))
        (C' * (1/√n * discrepancy _ n (law μ n) (law ν n)^(1/(E:ℝ)))) := by
  obtain ⟨C₁, C10, hC₁⟩ := cut_mass c hb hh
  set L := LostLabels.largest c * (2*h-1) with hL
  have L0 : 0 < L := Nat.mul_pos hb (by omega)
  have N0 : (0:ℝ) < ((2*h : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 2*h)
  have k0 := K_nonneg (2*h)
  refine ⟨K (2*h) * (C₁ / (1/((2*h : ℕ):ℝ))^L) + (1 + ((2*h : ℕ):ℝ)) * (K (2*h) * (1+C)), by positivity,
    fun n hn μ ν pμ pν S cS hμ hν mass => ?_⟩
  have sing := singletons (block_separates (c := c) hb)
  set D := discrepancy _ n (law μ n) (law ν n) with hD
  have D0 : 0 ≤ D := disc_nonneg _ _ _
  have tot (ρ : Measure (Types (LostLabels.renamings c))) [IsProbabilityMeasure ρ]
      (hρ : ∀ᵐ x ∂ρ, x ∈ S) : ∑ x ∈ S, ρ.real {x} = 1 := by
    have := LostPrinciple.integral_atoms hρ 1
    simpa using this.symm
  obtain ⟨π, plan, cost⟩ := plan_of_mass E0 C0 D0 (fun x => measureReal_nonneg)
    (fun x => measureReal_nonneg) (tot μ hμ) (tot ν hν) mass
  have θ0 : 0 ≤ D^(1/(E:ℝ)) := Real.rpow_nonneg D0 _
  obtain ⟨π', plan', long, cheap⟩ := combine (hn := (le_trans L0 hn : 1 ≤ n)) (N := 2*h) (by omega) cS plan
    (M := K (2*h) * ((1+C) * D^(1/(E:ℝ)))) (Z := C₁ * D / (1/((2*h : ℕ):ℝ))^L) (by positivity)
    (cost.trans (mul_le_mul_of_nonneg_right (K_mono cS) (by positivity)))
    fun A hA cross => hC₁ n hn μ ν pμ pν S A cS hμ hν hA _ (by positivity) (by
      rw [div_le_one N0]; exact_mod_cast (by omega : 1 ≤ 2*h)) cross
  obtain ⟨ρ, m1, m2, int⟩ := coupling_of_plan hμ hν plan'
  have δ0 : 0 ≤ 1/√(n:ℝ) := by positivity
  refine ⟨ρ, ⟨m1, m2⟩, ?_, ?_⟩
  · have e := int (fun z => if 1/√n < typeDist _ z.1 z.2 then 1 else 0) fun z => by
      split_ifs <;> norm_num
    refine (le_of_eq (lintegral_congr fun z => ?_)).trans (e.le.trans (ENNReal.ofReal_le_ofReal ?_))
    · split_ifs <;> simp
    · simp only [mul_ite, mul_one, mul_zero]
      refine long.trans ?_
      rw [add_mul]
      have : 0 ≤ (1 + ((2*h : ℕ):ℝ)) * (K (2*h) * (1+C)) * D := by positivity
      calc _ = K (2*h) * (C₁ / (1/((2*h : ℕ):ℝ))^L) * D := by ring
        _ ≤ _ := by linarith
  · have e := int (fun z => if typeDist _ z.1 z.2 ≤ 1/√n then typeDist _ z.1 z.2 else 0) fun z => by
      split_ifs
      · exact typeDist_nonneg _ _
      · exact le_rfl
    refine (le_of_eq (lintegral_congr fun z => ?_)).trans (e.le.trans (ENNReal.ofReal_le_ofReal ?_))
    · split_ifs <;> simp
    · simp only [mul_ite, mul_zero]
      refine cheap.trans ?_
      rw [add_mul]
      have : 0 ≤ K (2*h) * (C₁ / (1/((2*h : ℕ):ℝ))^L) * (1/√n * D^(1/(E:ℝ))) := by positivity
      calc _ = (1 + ((2*h : ℕ):ℝ)) * (K (2*h) * (1+C)) * (1/√n * D^(1/(E:ℝ))) := by ring
        _ ≤ _ := by linarith

end LostMove
