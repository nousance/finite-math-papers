module

public import Review.BallsNormalProof.Law

@[expose] public section

/-! # Two independent strips -/

noncomputable section
namespace BallsNormal
open Finset MeasureTheory
open scoped Classical ENNReal

/-! ## Marginals of independent normal variables -/

lemma marginal {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι → κ) (he : Function.Injective e) :
    Measure.map (fun ξ : κ → ℝ => fun a => ξ (e a)) (gauss κ) = gauss ι := by
  symm
  unfold gauss
  refine Measure.pi_eq fun s hs => ?_
  have m : Measurable (fun ξ : κ → ℝ => fun a => ξ (e a)) := by fun_prop
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  set t : κ → Set ℝ := fun b => if h : ∃ a, e a = b then s h.choose else Set.univ with ht
  have te : ∀ a, t (e a) = s a := by
    intro a
    have h : ∃ a', e a' = e a := ⟨a, rfl⟩
    simp only [ht]; rw [dif_pos h]; exact congrArg s (he h.choose_spec)
  have tn : ∀ b, b ∉ (univ : Finset ι).image e → t b = Set.univ := by
    intro b hb
    have : ¬ ∃ a, e a = b := fun ⟨a, ha⟩ => hb (mem_image.2 ⟨a, mem_univ _, ha⟩)
    simp only [ht]; rw [dif_neg this]
  have eq : (fun ξ : κ → ℝ => fun a => ξ (e a)) ⁻¹' (Set.pi Set.univ s) = Set.pi Set.univ t := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h b
      by_cases hb : b ∈ (univ : Finset ι).image e
      · obtain ⟨a, _, rfl⟩ := mem_image.1 hb; rw [te]; exact h a
      · rw [tn b hb]; trivial
    · intro h a; rw [← te]; exact h (e a)
  rw [eq, Measure.pi_pi]
  rw [← prod_subset (subset_univ ((univ : Finset ι).image e)) fun b _ hb => by rw [tn b hb]; exact measure_univ,
    prod_image fun a _ b _ h => he h]
  exact prod_congr rfl fun a _ => by rw [te]

/-! ## Half-spaces -/

section half
variable {T F F1 F2 : Type} [Fintype T] [Fintype F] [Fintype F1] [Fintype F2]

def form (α : T → F → ℝ) (x : F → ℝ) (a : T) : ℝ := ∑ A, α a A * x A

/-- The intersection of the half-spaces with thresholds t. -/
def half (α : T → F → ℝ) (t : T → ℝ) : Set (F → ℝ) := {x | ∀ a, t a < form α x a}

lemma form_cont (α : T → F → ℝ) (a : T) : Continuous fun x => form α x a := by unfold form; fun_prop

lemma half_meas (α : T → F → ℝ) (t : T → ℝ) : MeasurableSet (half α t) := by
  have : half α t = ⋂ a, {x | t a < form α x a} := by ext; simp [half]
  rw [this]
  exact MeasurableSet.iInter fun a => (isOpen_lt continuous_const (form_cont α a)).measurableSet

lemma half_thick (α : T → F → ℝ) {B : ℝ} (hB : ∀ a A, |α a A| ≤ B) (t : T → ℝ) {δ : ℝ} :
    Metric.thickening δ (half α t) ⊆ half α fun a => t a - Fintype.card F * (B * δ) := by
  intro x hx a
  obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.1 hx
  have δ0 : 0 < δ := lt_of_le_of_lt dist_nonneg hd
  have h1 := hy a
  have h2 : form α y a - form α x a ≤ Fintype.card F * (B * δ) := by
    unfold form
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _A : F, B * δ := by
          refine sum_le_sum fun A _ => ?_
          rw [← mul_sub]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          refine mul_le_mul (hB a A) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hB a A))
          have := (dist_le_pi_dist x y A).trans hd.le
          rwa [Real.dist_eq, abs_sub_comm] at this
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- A pair of points in the half-spaces. -/
def pairs (α : T → F1 → ℝ) (β : T → F2 → ℝ) (t : T → ℝ) : Set ((F1 → ℝ) × (F2 → ℝ)) :=
  {x | ∀ a, t a < form α x.1 a + form β x.2 a}

lemma pairs_meas (α : T → F1 → ℝ) (β : T → F2 → ℝ) (t : T → ℝ) : MeasurableSet (pairs α β t) := by
  have : pairs α β t = ⋂ a, {x | t a < form α x.1 a + form β x.2 a} := by ext; simp [pairs]
  rw [this]
  exact MeasurableSet.iInter fun a => (isOpen_lt continuous_const
    (((form_cont α a).comp continuous_fst).add ((form_cont β a).comp continuous_snd))).measurableSet

/-- A law given by a finite list of points. -/
def avg {ι : Type} (L : Finset ι) (v : ι → F → ℝ) (U : Set (F → ℝ)) : ℝ := (#{f ∈ L | v f ∈ U} : ℝ) / #L

def avg2 {ι₁ ι₂ : Type} (L1 : Finset ι₁) (L2 : Finset ι₂) (v1 : ι₁ → F1 → ℝ) (v2 : ι₂ → F2 → ℝ)
    (U : Set ((F1 → ℝ) × (F2 → ℝ))) : ℝ := (#{f ∈ L1 ×ˢ L2 | (v1 f.1, v2 f.2) ∈ U} : ℝ) / (#L1 * #L2)

lemma pairs_left (α : T → F1 → ℝ) (β : T → F2 → ℝ) (t : T → ℝ) (y : F2 → ℝ) (x : F1 → ℝ) :
    (x, y) ∈ pairs α β t ↔ x ∈ half α fun a => t a - form β y a := by
  simp only [pairs, half, Set.mem_setOf_eq, sub_lt_iff_lt_add]

lemma pairs_right (α : T → F1 → ℝ) (β : T → F2 → ℝ) (t : T → ℝ) (y : F2 → ℝ) (x : F1 → ℝ) :
    (x, y) ∈ pairs α β t ↔ y ∈ half β fun a => t a - form α x a := by
  simp only [pairs, half, Set.mem_setOf_eq, sub_lt_iff_lt_add']

lemma avg2_eq {ι₁ ι₂ : Type} (L1 : Finset ι₁) (L2 : Finset ι₂) (v1 : ι₁ → F1 → ℝ) (v2 : ι₂ → F2 → ℝ)
    (α : T → F1 → ℝ) (β : T → F2 → ℝ) (t : T → ℝ) :
    avg2 L1 L2 v1 v2 (pairs α β t) = (∑ f ∈ L2, avg L1 v1 (half α fun a => t a - form β (v2 f) a)) / #L2 := by
  unfold avg2 avg
  rw [← sum_div, div_div]
  congr 1
  simp only [card_filter]
  push_cast
  rw [sum_product_right]
  exact sum_congr rfl fun f _ => sum_congr rfl fun g _ => by simp only [pairs_left]

/-- The Gaussian average of the finite law. -/
lemma mixed {ι₂ : Type} (L2 : Finset ι₂) (v2 : ι₂ → F2 → ℝ)
    (α : T → F1 → ℝ) (β : T → F2 → ℝ) (t : T → ℝ) :
    (∑ f ∈ L2, (gauss F1).real (half α fun a => t a - form β (v2 f) a)) / #L2 =
      ∫ x, avg L2 v2 (half β fun a => t a - form α x a) ∂(gauss F1) := by
  have e : ∀ x : F1 → ℝ, avg L2 v2 (half β fun a => t a - form α x a) =
      (∑ f ∈ L2, (half α fun a => t a - form β (v2 f) a).indicator (fun _ => (1 : ℝ)) x) / #L2 := by
    intro x
    unfold avg
    rw [card_filter]; push_cast
    congr 1
    refine sum_congr rfl fun f _ => ?_
    rw [Set.indicator_apply, ← pairs_left, ← pairs_right]
  simp only [e]
  rw [integral_div, integral_finsetSum]
  · congr 1
    exact sum_congr rfl fun f _ => by
      rw [integral_indicator_const _ (half_meas _ _)]; simp
  · intro f _
    exact (integrable_const _).indicator (half_meas _ _)

lemma prod_eq (α : T → F1 → ℝ) (β : T → F2 → ℝ) (t : T → ℝ) :
    ((gauss F1).prod (gauss F2)).real (pairs α β t) =
      ∫ x, (gauss F2).real (half β fun a => t a - form α x a) ∂(gauss F1) := by
  have h := integral_prod (μ := gauss F1) (ν := gauss F2) ((pairs α β t).indicator fun _ => (1 : ℝ))
    ((integrable_const _).indicator (pairs_meas α β t))
  rw [integral_indicator_const _ (pairs_meas α β t)] at h
  simp only [smul_eq_mul, mul_one] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  have : (fun y => (pairs α β t).indicator (fun _ => (1 : ℝ)) (x, y)) =
      (half β fun a => t a - form α x a).indicator fun _ => (1 : ℝ) := by
    funext y; simp only [Set.indicator_apply, pairs_right]
  rw [this, integral_indicator_const _ (half_meas _ _)]; simp

lemma mixed_int {ι₂ : Type} (L2 : Finset ι₂) (v2 : ι₂ → F2 → ℝ)
    (α : T → F1 → ℝ) (β : T → F2 → ℝ) (t : T → ℝ) :
    Integrable (fun x => avg L2 v2 (half β fun a => t a - form α x a)) (gauss F1) := by
  have e : (fun x : F1 → ℝ => avg L2 v2 (half β fun a => t a - form α x a)) = fun x =>
      (∑ f ∈ L2, (half α fun a => t a - form β (v2 f) a).indicator (fun _ => (1 : ℝ)) x) / #L2 := by
    funext x
    unfold avg
    rw [card_filter]; push_cast
    congr 1
    refine sum_congr rfl fun f _ => ?_
    rw [Set.indicator_apply, ← pairs_left, ← pairs_right]
  rw [e]
  exact (integrable_finsetSum _ fun f _ => (integrable_const _).indicator (half_meas _ _)).div_const _

lemma prod_int (α : T → F1 → ℝ) (β : T → F2 → ℝ) (t : T → ℝ) :
    Integrable (fun x => (gauss F2).real (half β fun a => t a - form α x a)) (gauss F1) := by
  have h := ((integrable_const (1 : ℝ)).indicator (pairs_meas α β t) : Integrable _ ((gauss F1).prod (gauss F2))).integral_prod_left
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  have : (fun y => (pairs α β t).indicator (fun _ => (1 : ℝ)) (x, y)) =
      (half β fun a => t a - form α x a).indicator fun _ => (1 : ℝ) := by
    funext y; simp only [Set.indicator_apply, pairs_right]
  rw [this, integral_indicator_const _ (half_meas _ _)]; simp

/-- Two independent finite laws, each close to independent normal variables. -/
theorem product {ι₁ ι₂ : Type} {L1 : Finset ι₁} {L2 : Finset ι₂} (n1 : L1.Nonempty) (n2 : L2.Nonempty)
    {v1 : ι₁ → F1 → ℝ} {v2 : ι₂ → F2 → ℝ} {α : T → F1 → ℝ} {β : T → F2 → ℝ} {ε η Δ1 Δ2 : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1)
    (h0 : 0 ≤ η)
    (h1 : ∀ t : T → ℝ, avg L1 v1 (half α t) ≤ (1 + ε) * (gauss F1).real (half α fun a => t a - Δ1) + η ∧
      (gauss F1).real (half α t) ≤ (1 + ε) * avg L1 v1 (half α fun a => t a - Δ1) + η)
    (h2 : ∀ t : T → ℝ, avg L2 v2 (half β t) ≤ (1 + ε) * (gauss F2).real (half β fun a => t a - Δ2) + η ∧
      (gauss F2).real (half β t) ≤ (1 + ε) * avg L2 v2 (half β fun a => t a - Δ2) + η) (t : T → ℝ) :
    avg2 L1 L2 v1 v2 (pairs α β t) ≤
      (1 + 3 * ε) * ((gauss F1).prod (gauss F2)).real (pairs α β fun a => t a - Δ1 - Δ2) + 3 * η ∧
    ((gauss F1).prod (gauss F2)).real (pairs α β t) ≤
      (1 + 3 * ε) * avg2 L1 L2 v1 v2 (pairs α β fun a => t a - Δ1 - Δ2) + 3 * η := by
  have N2 : (0 : ℝ) < #L2 := by exact_mod_cast n2.card_pos
  have shift1 : ∀ (t : T → ℝ) (y : F2 → ℝ), (fun a => t a - form β y a - Δ1) = fun a => (t a - Δ1) - form β y a :=
    fun t y => funext fun a => by ring
  have shift2 : ∀ (t : T → ℝ) (x : F1 → ℝ), (fun a => t a - form α x a - Δ2) = fun a => (t a - Δ2) - form α x a :=
    fun t y => funext fun a => by ring
  have sq : (1 + ε) * (1 + ε) ≤ 1 + 3 * ε := by nlinarith
  have consts : ∫ _x : F1 → ℝ, η ∂(gauss F1) = η := by simp
  constructor
  · have a1 : avg2 L1 L2 v1 v2 (pairs α β t) ≤
        (1 + ε) * ((∑ f ∈ L2, (gauss F1).real (half α fun a => (t a - Δ1) - form β (v2 f) a)) / #L2) + η := by
      rw [avg2_eq, div_le_iff₀ N2]
      calc _ ≤ ∑ f ∈ L2, ((1 + ε) * (gauss F1).real (half α fun a => (t a - Δ1) - form β (v2 f) a) + η) :=
            sum_le_sum fun f _ => by have := (h1 fun a => t a - form β (v2 f) a).1; rwa [shift1] at this
        _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; field_simp
    have a2 : (∑ f ∈ L2, (gauss F1).real (half α fun a => (t a - Δ1) - form β (v2 f) a)) / #L2 ≤
        (1 + ε) * ((gauss F1).prod (gauss F2)).real (pairs α β fun a => t a - Δ1 - Δ2) + η := by
      rw [mixed L2 v2 α β fun a => t a - Δ1, prod_eq, ← integral_const_mul]
      nth_rewrite 1 [← consts]
      rw [← integral_add ((prod_int α β _).const_mul _) (integrable_const _)]
      refine integral_mono (mixed_int _ _ _ _ _) (((prod_int α β _).const_mul _).add (integrable_const _)) fun x => ?_
      have := (h2 fun a => (t a - Δ1) - form α x a).1
      rwa [shift2] at this
    have g0 : 0 ≤ ((gauss F1).prod (gauss F2)).real (pairs α β fun a => t a - Δ1 - Δ2) := measureReal_nonneg
    set g := ((gauss F1).prod (gauss F2)).real (pairs α β fun a => t a - Δ1 - Δ2)
    calc _ ≤ (1 + ε) * ((1 + ε) * g + η) + η := a1.trans (by gcongr)
      _ = (1 + ε) * (1 + ε) * g + (2 + ε) * η := by ring
      _ ≤ _ := by gcongr; linarith
  · have a1 : ((gauss F1).prod (gauss F2)).real (pairs α β t) ≤
        (1 + ε) * ((∑ f ∈ L2, (gauss F1).real (half α fun a => (t a - Δ2) - form β (v2 f) a)) / #L2) + η := by
      rw [mixed L2 v2 α β fun a => t a - Δ2, prod_eq, ← integral_const_mul]
      nth_rewrite 1 [← consts]
      rw [← integral_add ((mixed_int _ _ α β _).const_mul _) (integrable_const _)]
      refine integral_mono (prod_int _ _ _) (((mixed_int _ _ α β _).const_mul _).add (integrable_const _)) fun x => ?_
      have := (h2 fun a => t a - form α x a).2
      rwa [shift2] at this
    have a2 : (∑ f ∈ L2, (gauss F1).real (half α fun a => (t a - Δ2) - form β (v2 f) a)) / #L2 ≤
        (1 + ε) * avg2 L1 L2 v1 v2 (pairs α β fun a => t a - Δ1 - Δ2) + η := by
      rw [avg2_eq, div_le_iff₀ N2]
      calc _ ≤ ∑ f ∈ L2, ((1 + ε) * avg L1 v1 (half α fun a => (t a - Δ1 - Δ2) - form β (v2 f) a) + η) :=
            sum_le_sum fun f _ => by
              have := (h1 fun a => (t a - Δ2) - form β (v2 f) a).2
              have e : (fun a => t a - Δ2 - form β (v2 f) a - Δ1) = fun a => (t a - Δ1 - Δ2) - form β (v2 f) a :=
                funext fun a => by ring
              rwa [e] at this
        _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; field_simp
    have g0 : 0 ≤ avg2 L1 L2 v1 v2 (pairs α β fun a => t a - Δ1 - Δ2) := by unfold avg2; positivity
    set g := avg2 L1 L2 v1 v2 (pairs α β fun a => t a - Δ1 - Δ2)
    calc _ ≤ (1 + ε) * ((1 + ε) * g + η) + η := a1.trans (by gcongr)
      _ = (1 + ε) * (1 + ε) * g + (2 + ε) * η := by ring
      _ ≤ _ := by gcongr; linarith

end half

end BallsNormal
