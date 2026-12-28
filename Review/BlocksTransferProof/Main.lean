module

public import Review.BlocksTransferProof.Glue
public import Review.BlocksTransferProof.Cut
public import Review.BlocksRatesProof.Bridge

set_option linter.unusedSectionVars false
@[expose] public section

/-! # From the distances of the projections to the distance of two laws -/

noncomputable section
open Finset MeasureTheory LostStable
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Transfer

variable {ι : Type*} [Fintype ι]

/-- The least mean distance over all couplings. -/
def wass {X : Type*} [MeasurableSpace X] [EDist X] (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : π.map Prod.fst = μ ∧ π.map Prod.snd = ν), ∫⁻ z, edist z.1 z.2 ∂π

/-- The entries outside B, followed by the sum inside. -/
def project (B : Finset ι) (p : ι → ℝ) : Option {i // i ∉ B} → ℝ
  | some i => p i
  | none => ∑ i ∈ B, p i

theorem project_measurable (B : Finset ι) : Measurable (project B) := by
  refine measurable_pi_iff.mpr fun o => ?_
  cases o with
  | some i => exact measurable_pi_apply i.1
  | none => exact Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i

/-- A plan bounds the distance. -/
theorem wass_le {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Finset (ι → ℝ)} (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    {π : (ι → ℝ) → (ι → ℝ) → ℝ} (plan : Plan S (fun x => μ.real {x}) (fun x => ν.real {x}) π) :
    wass μ ν ≤ ENNReal.ofReal (∑ x ∈ S, ∑ y ∈ S, π x y * dist x y) := by
  let ρ : Measure ((ι → ℝ) × (ι → ℝ)) :=
    ∑ z ∈ S ×ˢ S, ENNReal.ofReal (π z.1 z.2) • Measure.dirac z
  have marg {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ S)
      {f : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)} (hf : Measurable f)
      (h : ∀ x ∈ S, ∑ z ∈ S ×ˢ S, π z.1 z.2 * (if f z = x then 1 else 0) = ν.real {x})
      (maps : ∀ z ∈ S ×ˢ S, f z ∈ S) : ρ.map f = ν := by
    have app (A : Set (ι → ℝ)) (hA : MeasurableSet A) : ρ.map f A =
        ∑ z ∈ S ×ˢ S, ENNReal.ofReal (π z.1 z.2) * A.indicator 1 (f z) := by
      rw [Measure.map_apply hf hA]
      simp only [ρ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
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
      change ρ.map f ((S : Set (ι → ℝ))ᶜ) = 0
      rw [app _ (Finset.measurableSet S).compl]
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [Set.indicator_of_notMem (by simpa using maps z hz), mul_zero]
    have : IsFiniteMeasure (ρ.map f) := by
      refine ⟨?_⟩
      rw [app _ MeasurableSet.univ]
      exact ENNReal.sum_lt_top.mpr fun z _ => by simp [ENNReal.ofReal_lt_top]
    exact LostPrinciple.eq_of_atoms ae hν fun x hx => by
      rw [Measure.real, single x hx]; rfl
  have m1 : ρ.map Prod.fst = μ := by
    refine marg hμ measurable_fst (fun x hx => ?_) fun z hz => (Finset.mem_product.mp hz).1
    rw [Finset.sum_product, ← plan.left x hx]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd hx h)]
    simp
  have m2 : ρ.map Prod.snd = ν := by
    refine marg hν measurable_snd (fun x hx => ?_) fun z hz => (Finset.mem_product.mp hz).2
    rw [Finset.sum_product_right, ← plan.right x hx]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd hx h)]
    simp
  refine (iInf₂_le ρ ⟨m1, m2⟩).trans ?_
  simp only [ρ]
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [← Finset.sum_product', ENNReal.ofReal_sum_of_nonneg fun z _ =>
    mul_nonneg (plan.nonneg _ _) dist_nonneg]
  exact Finset.sum_le_sum fun z _ => by
    rw [ENNReal.ofReal_mul (plan.nonneg _ _), edist_dist]

/-- A class of points that is far from the others in a projection has nearly the same mass
under both laws. -/
theorem class_mass {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z : Finset (ι → ℝ)} (cμ : ∀ᵐ x ∂μ, x ∈ Z) (cν : ∀ᵐ x ∂ν, x ∈ Z) (B : Finset ι) {t : ℝ}
    (ht : 0 < t) {T : Finset (ι → ℝ)}
    (far : ∀ x ∈ T, ∀ y ∈ Z \ T, ¬ closeOut t B x y) :
    ENNReal.ofReal (t * |∑ z ∈ T, (μ.real {z} - ν.real {z})|) ≤
      wass (μ.map (project B)) (ν.map (project B)) := by
  refine le_iInf₂ fun π hπ => ?_
  have mp := project_measurable B
  have pB : ∀ (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ], IsProbabilityMeasure (ρ.map (project B)) :=
    fun ρ _ => ⟨by rw [Measure.map_apply mp MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have pπ : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have := (pB μ).measure_univ
    rw [← hπ.1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
    exact this
  let Q := T.image (project B)
  let R := Z.image (project B)
  have mQ : MeasurableSet (Q : Set (Option {i // i ∉ B} → ℝ)) := Q.measurableSet
  -- far classes stay apart in the projection
  have apart : ∀ x ∈ T, ∀ y ∈ Z \ T, t < dist (project B x) (project B y) := by
    intro x hx y hy
    by_contra le
    refine far x hx y hy fun i hi => ?_
    have := dist_le_pi_dist (project B x) (project B y) (some ⟨i, hi⟩)
    rw [Real.dist_eq] at this
    exact this.trans (not_lt.mp le)
  have mass : ∀ (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, x ∈ Z) →
      (ρ.map (project B)).real Q = ∑ z ∈ T, ρ.real {z} := by
    intro ρ _ cρ
    have e : (ρ.map (project B)) Q = ρ T := by
      rw [Measure.map_apply mp mQ]
      refine measure_congr ?_
      filter_upwards [cρ] with x hx
      refine ⟨fun h => ?_, fun h =>
        Finset.mem_coe.mpr (Finset.mem_image_of_mem (project B) (Finset.mem_coe.mp h))⟩
      obtain ⟨z, hz, e⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
      by_contra no
      have := apart z hz x (Finset.mem_sdiff.mpr ⟨hx, no⟩)
      rw [e, dist_self] at this
      exact absurd this (not_lt.mpr ht.le)
    rw [Measure.real, e]
    exact (sum_measureReal_singleton T).symm
  have on1 : ∀ᵐ z ∂π, z.1 ∈ R := by
    refine ae_of_ae_map (p := fun x => x ∈ R) measurable_fst.aemeasurable ?_
    rw [hπ.1]
    refine (ae_map_iff mp.aemeasurable R.measurableSet).mpr ?_
    exact cμ.mono fun x hx => Finset.mem_image_of_mem _ hx
  have on2 : ∀ᵐ z ∂π, z.2 ∈ R := by
    refine ae_of_ae_map (p := fun x => x ∈ R) measurable_snd.aemeasurable ?_
    rw [hπ.2]
    refine (ae_map_iff mp.aemeasurable R.measurableSet).mpr ?_
    exact cν.mono fun x hx => Finset.mem_image_of_mem _ hx
  let E : Set ((Option {i // i ∉ B} → ℝ) × (Option {i // i ∉ B} → ℝ)) :=
    {z | ENNReal.ofReal t ≤ edist z.1 z.2}
  have move : ∀ z ∈ (R ×ˢ R : Finset _), (z.1 ∈ Q ↔ ¬ z.2 ∈ Q) → z ∈ E := by
    rintro ⟨x, y⟩ hz hxy
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
    change ENNReal.ofReal t ≤ edist (project B p) (project B q)
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have inT : ∀ r ∈ Z, r ∉ T → project B r ∈ Q → False := by
      intro r hr no h
      obtain ⟨z, hz, e⟩ := Finset.mem_image.mp h
      have := apart z hz r (Finset.mem_sdiff.mpr ⟨hr, no⟩)
      rw [e, dist_self] at this
      exact absurd this (not_lt.mpr ht.le)
    by_cases k : p ∈ T
    · have : q ∉ T := fun k' => hxy.mp (Finset.mem_image_of_mem _ k) (Finset.mem_image_of_mem _ k')
      exact (apart p k q (Finset.mem_sdiff.mpr ⟨hq, this⟩)).le
    · have : q ∈ T := by
        by_contra k'
        exact inT p hp k (hxy.mpr fun h => inT q hq k' h)
      rw [dist_comm]
      exact (apart q this p (Finset.mem_sdiff.mpr ⟨hp, k⟩)).le
  have ineq : ∀ (f g : (Option {i // i ∉ B} → ℝ) × (Option {i // i ∉ B} → ℝ) → (Option {i // i ∉ B} → ℝ)),
      (∀ᵐ z ∂π, f z ∈ Q → g z ∉ Q → z ∈ E) → π (f ⁻¹' Q) ≤ π (g ⁻¹' Q) + π E := by
    intro f g h
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [h] with z hz k
    by_cases k' : g z ∈ Q
    · exact Or.inl k'
    · exact Or.inr (hz k k')
  have i1 := ineq Prod.fst Prod.snd (by
    filter_upwards [on1, on2] with z h1 h2 k k'
    exact move z (Finset.mem_product.mpr ⟨h1, h2⟩) ⟨fun _ => k', fun _ => k⟩)
  have i2 := ineq Prod.snd Prod.fst (by
    filter_upwards [on1, on2] with z h1 h2 k k'
    exact move z (Finset.mem_product.mpr ⟨h1, h2⟩) ⟨fun h => absurd h k', fun h => absurd k h⟩)
  rw [← Measure.map_apply measurable_fst mQ, ← Measure.map_apply measurable_snd mQ, hπ.1, hπ.2] at i1 i2
  have fin := pB μ
  have fin' := pB ν
  have r1 := ENNReal.toReal_mono (by finiteness) i1
  have r2 := ENNReal.toReal_mono (by finiteness) i2
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at r1 r2
  have diff : |∑ z ∈ T, (μ.real {z} - ν.real {z})| ≤ π.real E := by
    rw [Finset.sum_sub_distrib, ← mass μ cμ, ← mass ν cν, abs_le]
    unfold Measure.real
    constructor <;> linarith
  have markov := mul_meas_ge_le_lintegral₀ (μ := π)
    (f := fun z : (Option {i // i ∉ B} → ℝ) × (Option {i // i ∉ B} → ℝ) => edist z.1 z.2)
    (measurable_edist).aemeasurable (ENNReal.ofReal t)
  refine le_trans ?_ markov
  rw [ENNReal.ofReal_mul ht.le]
  refine mul_le_mul_right ?_ _
  exact (ENNReal.ofReal_le_ofReal diff).trans (ENNReal.ofReal_toReal (by finiteness)).le

theorem wass_self {μ : Measure (ι → ℝ)} : wass μ μ = 0 := by
  refine le_antisymm ?_ (bot_le)
  have m : Measurable fun x : ι → ℝ => (x, x) := measurable_id.prodMk measurable_id
  refine (iInf₂_le (μ.map fun x => (x, x)) ⟨?_, ?_⟩).trans ?_
  · rw [lintegral_map measurable_edist m]; simp
  · rw [Measure.map_map measurable_fst m]; exact Measure.map_id
  · rw [Measure.map_map measurable_snd m]; exact Measure.map_id

theorem transfer_bound {b : ℕ} (hb : 2 ≤ b) (hm : b ≤ Fintype.card ι) {s : ℕ}
    (hF : s < bound (Fintype.card ι) b) {μ ν : Measure (ι → ℝ)} (hμ : isLaw μ) (hν : isLaw ν)
    (carried : ∃ Z : Finset (ι → ℝ), Z.card ≤ s ∧ (∀ᵐ p ∂μ, p ∈ Z) ∧ ∀ᵐ p ∂ν, p ∈ Z) :
    wass μ ν ≤ ((3 * s * (s-1) * s.factorial * (Fintype.card ι * s).factorial : ℕ) : ℝ≥0∞) *
      ⨆ B : {B : Finset ι // B.card = b}, wass (μ.map (project B.1)) (ν.map (project B.1)) := by
  obtain ⟨Z₀, c0, cμ₀, cν₀⟩ := carried
  have pμ := hμ.1
  have pν := hν.1
  set Z := Z₀.filter fun p => p ∈ simplex ι with hZ
  have cμ : ∀ᵐ p ∂μ, p ∈ Z := by
    filter_upwards [cμ₀, hμ.2] with p h1 h2; exact Finset.mem_filter.mpr ⟨h1, h2⟩
  have cν : ∀ᵐ p ∂ν, p ∈ Z := by
    filter_upwards [cν₀, hν.2] with p h1 h2; exact Finset.mem_filter.mpr ⟨h1, h2⟩
  have cZ : Z.card ≤ s := (Finset.card_le_card (Finset.filter_subset _ _)).trans c0
  have sums : ∀ z ∈ Z, ∑ i, z i = 1 := fun z hz => (Finset.mem_filter.mp hz).2.2
  have tot : ∀ (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, x ∈ Z) →
      ∑ z ∈ Z, ρ.real {z} = 1 := by
    intro ρ _ cρ
    rw [sum_measureReal_singleton, Measure.real]
    have : ρ (Z : Set (ι → ℝ)) = 1 := (prob_compl_eq_zero_iff Z.measurableSet).mp (ae_iff.mp cρ)
    rw [this]; rfl
  have ne : Z.Nonempty := by
    by_contra k
    rw [Finset.not_nonempty_iff_eq_empty] at k
    have := tot μ cμ
    rw [k, Finset.sum_empty] at this
    norm_num at this
  have zpos := Finset.card_pos.mpr ne
  set D := ⨆ B : {B : Finset ι // B.card = b}, wass (μ.map (project B.1)) (ν.map (project B.1)) with hD
  by_cases s2 : s < 2
  · -- a common single point
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : Z.card = 1)
    have t1 := tot μ cμ
    have t2 := tot ν cν
    have : μ = ν := LostPrinciple.eq_of_atoms cμ cν fun x hx => by
      rw [hz, Finset.sum_singleton] at t1 t2
      rw [hz, Finset.mem_singleton] at hx
      rw [hx, t1, t2]
    rw [this, wass_self]; exact bot_le
  set c : ℕ := 3 * s * (s-1) * s.factorial * (Fintype.card ι * s).factorial with hc
  have cpos : c ≠ 0 := by
    have h1 := Nat.factorial_pos s
    have h2 := Nat.factorial_pos (Fintype.card ι * s)
    have h3 : 0 < s - 1 := by omega
    have : 0 < c := by rw [hc]; have : 0 < s := by omega
                       positivity
    exact this.ne'
  by_cases top : D = ⊤
  · rw [top, ENNReal.mul_top (by exact_mod_cast cpos)]; exact le_top
  set ω := D.toReal with hω
  have ω0 : 0 ≤ ω := ENNReal.toReal_nonneg
  have classes : ∀ t : ℝ, 0 < t → ∀ B : Finset ι, B.card = b → ∀ T ⊆ Z,
      (∀ x ∈ T, ∀ y ∈ Z \ T, ¬ closeOut t B x y) →
      t * |∑ z ∈ T, (μ.real {z} - ν.real {z})| ≤ ω := by
    intro t ht B hB T _ far
    have h1 := class_mass cμ cν B ht far
    have h2 : wass (μ.map (project B)) (ν.map (project B)) ≤ D :=
      le_iSup (fun B : {B : Finset ι // B.card = b} =>
        wass (μ.map (project B.1)) (ν.map (project B.1))) ⟨B, hB⟩
    exact (ENNReal.ofReal_le_iff_le_toReal top).mp (h1.trans h2)
  set M : ℝ := 3 * (Fintype.card ι * s).factorial * (s * s.factorial * ω) with hM
  have M0 : 0 ≤ M := by positivity
  have bal : Balanced dist Z (fun z => μ.real {z}) (fun z => ν.real {z}) M := by
    intro A hA _ _ g g0 far
    rcases g0.lt_or_eq with g0 | g0
    · set f : ℝ := ((Fintype.card ι * s).factorial : ℝ) with hf
      have f0 : 0 < f := by rw [hf]; exact_mod_cast Nat.factorial_pos _
      have := cut_mass hb hm sums cZ hF (w := fun z => μ.real {z} - ν.real {z}) (t := g / (3 * f))
        (by positivity) ω0 (classes _ (by positivity)) hA fun x hx y hy => by
          have e : 3 * (f * (g / (3 * f))) = g := by field_simp
          rw [← hf, e]; exact far x hx y (by convert hy)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
      rw [hM]
      linarith
    · rw [← g0, zero_mul]; exact M0
  obtain ⟨π, plan, cost⟩ := sharp_plan dist_self dist_comm dist_triangle (fun _ _ => dist_nonneg)
    (Z.card - 1) Z (by omega) _ _ M (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg)
    ((tot μ cμ).trans (tot ν cν).symm) bal
  refine (wass_le cμ cν plan).trans ((ENNReal.ofReal_le_ofReal cost).trans ?_)
  have le : ((Z.card - 1 : ℕ) : ℝ) * M ≤ (c : ℝ) * ω := by
    have h1 : ((Z.card - 1 : ℕ) : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right cZ 1
    refine (mul_le_mul_of_nonneg_right h1 M0).trans (le_of_eq ?_)
    rw [hM, hc]; push_cast; ring
  refine (ENNReal.ofReal_le_ofReal le).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal top]

end Transfer
end ChangingBlocks
