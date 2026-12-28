module

public import Review.BlocksDesignProof.Lip

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Pooled groups as labelled groups on fewer slots -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Design
open Rates Fit Transfer

variable {ι : Type*} [Fintype ι]

/-- The slot after pooling B. -/
def merged (B : Finset ι) (i : ι) : Option {i // i ∉ B} := if h : i ∉ B then some ⟨i, h⟩ else none

theorem merged_out {B : Finset ι} {i : ι} (h : i ∉ B) : merged B i = some ⟨i, h⟩ := dif_pos h

theorem merged_in {B : Finset ι} {i : ι} (h : i ∈ B) : merged B i = none := dif_neg (not_not.mpr h)

theorem project_eq (B : Finset ι) (p : ι → ℝ) (o : Option {i // i ∉ B}) :
    project B p o = ∑ i with merged B i = o, p i := by
  cases o with
  | some i =>
    have : (univ.filter fun j => merged B j = some i) = {i.1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases h : j ∈ B
      · rw [merged_in h]
        exact ⟨fun k => by simp at k, fun k => absurd (k ▸ h) i.2⟩
      · rw [merged_out h]
        exact ⟨fun k => congrArg Subtype.val (Option.some.inj k), fun k => congrArg some (Subtype.ext k)⟩
    rw [this, Finset.sum_singleton]; rfl
  | none =>
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : j ∈ B
    · simp [h, merged_in h]
    · simp [h, merged_out h]

theorem project_simplex (B : Finset ι) {p : ι → ℝ} (hp : p ∈ simplex ι) :
    project B p ∈ simplex (Option {i // i ∉ B}) := by
  refine ⟨fun o => ?_, ?_⟩
  · rw [project_eq]; exact Finset.sum_nonneg fun i _ => hp.1 i
  · simp only [project_eq]
    rw [Finset.sum_fiberwise]; exact hp.2

theorem project_law (B : Finset ι) {μ : Measure (ι → ℝ)} (hμ : isLaw μ) :
    isLaw (μ.map (project B)) := by
  have mp := project_measurable B
  have := hμ.1
  refine ⟨⟨by rw [Measure.map_apply mp MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_⟩
  have ms : MeasurableSet (simplex (Option {i // i ∉ B})) := by
    rw [← Rates.vec_range]; exact Rates.vec_embedding.measurableSet_range
  refine (ae_map_iff (p := fun q => q ∈ simplex (Option {i // i ∉ B})) mp.aemeasurable ms).mpr ?_
  exact hμ.2.mono fun p hp => project_simplex B hp

theorem project_carried (B : Finset ι) {μ : Measure (ι → ℝ)} {Z : Finset (ι → ℝ)}
    (h : ∀ᵐ p ∂μ, p ∈ Z) : ∀ᵐ q ∂μ.map (project B), q ∈ Z.image (project B) := by
  refine (ae_map_iff (p := fun q => q ∈ Z.image (project B)) (project_measurable B).aemeasurable
    (Z.image (project B)).measurableSet).mpr ?_
  exact h.mono fun p hp => Finset.mem_image_of_mem _ hp

theorem project_atMost (B : Finset ι) {μ : Measure (ι → ℝ)} {h : ℕ} (a : atMost h μ) :
    atMost h (μ.map (project B)) := by
  obtain ⟨s, hs, c⟩ := a
  exact ⟨s.image (project B), Finset.card_image_le.trans hs, project_carried B c⟩

/-- Probability of a result after pooling. -/
theorem one_project (B : Finset ι) {μ : Measure (ι → ℝ)} (hμ : isLaw μ) {n : ℕ}
    (y : Fin n → Option {i // i ∉ B}) :
    ∑ x with (fun t => merged B (x t)) = y, one μ x = one (μ.map (project B)) y := by
  rw [← event_eq hμ, eventChance, one,
    integral_map (project_measurable B).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [project_eq]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp [funext_iff]

/-- Mean over the pooled results. -/
theorem draws_project (B : Finset ι) {μ : Measure (ι → ℝ)} (hμ : isLaw μ) {n N : ℕ}
    (Ψ : (Fin N → Fin n → Option {i // i ∉ B}) → ℝ≥0∞) :
    ∑ y : Fin N → Fin n → ι, ENNReal.ofReal (LostSample.draws (one μ) y) *
        Ψ (fun j t => merged B (y j t)) =
      ∑ z, ENNReal.ofReal (LostSample.draws (one (μ.map (project B))) z) * Ψ z := by
  have := fiber_sum (J := Fin N) (fun (x : Fin n → ι) t => merged B (x t)) (one_nonneg hμ) Ψ
  simp only [LostSample.draws, ← one_project B hμ]
  convert this

/-- The mean of a function of one of several independent draws, for extended weights. -/
theorem marginal' {S J Y : Type*} [CommSemiring S] [Fintype J] [DecidableEq J] [Fintype Y]
    {P : Y → S} (P1 : ∑ y, P y = 1) (i : J) (g : Y → S) :
    ∑ d : J → Y, (∏ j, P (d j)) * g (d i) = ∑ y, P y * g y := by
  have e (x : J → Y) : (∏ j, P (x j)) * g (x i) =
      ∏ j, P (x j) * (if j = i then g (x j) else 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i]
    simp
  simp only [e]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : J => univ)
    fun j x => P x * (if j = i then g x else 1)]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, P1]
  · simp

theorem data_one {μ : Measure (ι → ℝ)} (hμ : isLaw μ) {b n N : ℕ}
    (B : {B : Finset ι // B.card = b}) (g : (Fin N → Fin n → ι) → ℝ≥0∞) :
    ∑ d : Data ι b n N, ENNReal.ofReal (dataChance μ d) * g (d B) =
      ∑ y, ENNReal.ofReal (LostSample.draws (one μ) y) * g y := by
  have p0 (y : Fin N → Fin n → ι) := LostSample.draws_nonneg (one_nonneg hμ) y
  have t : ∑ y : Fin N → Fin n → ι, ENNReal.ofReal (LostSample.draws (one μ) y) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => p0 y, LostSample.draws_total (one_total hμ n),
      ENNReal.ofReal_one]
  rw [← marginal' t B g]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [dataChance_eq, ENNReal.ofReal_prod_of_nonneg fun B _ => p0 _]

/-- Reports that look the same have the same pooled counts. -/
theorem merged_count {B : Finset ι} {n : ℕ} {x y : Fin n → ι} (h : pooled B n x y)
    (o : Option {i // i ∉ B}) :
    count (fun t => merged B (x t)) o = count (fun t => merged B (y t)) o := by
  have e (x : Fin n → ι) (i : {i // i ∉ B}) : count (fun t => merged B (x t)) (some i) = count x i := by
    unfold count
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases k : x t ∈ B
    · rw [merged_in k]
      exact ⟨fun h => by simp at h, fun h => absurd (h ▸ k) i.2⟩
    · rw [merged_out k]
      exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => congrArg some (Subtype.ext h)⟩
  cases o with
  | some i => rw [e, e]; exact h i.1 i.2
  | none =>
    have s1 := sum_count fun t => merged B (x t)
    have s2 := sum_count fun t => merged B (y t)
    rw [Fintype.sum_option] at s1 s2
    have : ∑ i : {i // i ∉ B}, count (fun t => merged B (x t)) (some i) =
        ∑ i : {i // i ∉ B}, count (fun t => merged B (y t)) (some i) :=
      Finset.sum_congr rfl fun i _ => by rw [e, e]; exact h i.1 i.2
    omega

theorem pooled_kind {R : Kind ι} (hR : R = lost ∨ R = pooled) {B : Finset ι} {n : ℕ}
    {x y : Fin n → ι} (h : R B n x y) : pooled B n x y := by
  rcases hR with rfl | rfl
  · exact pooled_of_lost h
  · exact h

end Design
end ChangingBlocks
