module

public import Review.LostTypicalProof.Laws
public import Review.LostTypicalProof.Decide
public import Review.LostTypesProof.Reflections
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Orbits that a report identifies
-/

noncomputable section
open MeasureTheory Finset LostOrbits
open scoped Classical Topology
namespace FiniteMath.LostRandom

variable {r : ℕ} {G : Subgroup ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))} {Ω : Set (Fin r → ℝ)}

/-- The law with weight w t at each orbit t of S. -/
def target (S : Finset (Orbits G Ω)) (w : Orbits G Ω → ℝ) : Measure (Orbits G Ω) :=
  ∑ t ∈ S, ENNReal.ofReal (w t) • Measure.dirac t

def certain (n : ℕ) (μ : Measure (Orbits G Ω)) : Prop :=
  ∀ ν : Measure (Orbits G Ω), IsProbabilityMeasure ν →
    (∀ f ∈ shown G Ω n, ∫ t, f t ∂ν = ∫ t, f t ∂μ) → ν = μ

def least (μ : Measure (Orbits G Ω)) : ℕ∞ := ⨅ (n : ℕ) (_ : certain n μ), (n : ℕ∞)

theorem target_mix (S : Finset (Orbits G Ω)) (w : Orbits G Ω → ℝ) :
    target S w = LostTypical.mix (fun t : S => t.1) fun t => w t.1 :=
  (Finset.sum_coe_sort S fun t => ENNReal.ofReal (w t) • Measure.dirac t).symm

theorem certain_mono {m n : ℕ} (h : m ≤ n) {μ : Measure (Orbits G Ω)} (hm : certain m μ) :
    certain n μ := fun ν hν k => hm ν hν fun f hf => k f ((shown_report G Ω).mono h hf)

section
variable [T2Space (Orbits G Ω)] [CompactSpace (Orbits G Ω)] [BorelSpace (Orbits G Ω)]
  [MeasurableSingletonClass (Orbits G Ω)]

theorem certain_subset {S S' : Finset (Orbits G Ω)} (sub : S ⊆ S') {w w' : Orbits G Ω → ℝ}
    (hw : ∀ t ∈ S, 0 < w t) (tw : ∑ t ∈ S, w t = 1) (hw' : ∀ t ∈ S', 0 < w' t)
    (tw' : ∑ t ∈ S', w' t = 1) {n : ℕ} (h : certain n (target S' w')) : certain n (target S w) := by
  intro ν hν k
  have fin (f : C(Orbits G Ω, ℝ)) (S : Finset (Orbits G Ω)) (w : Orbits G Ω → ℝ)
      (hw : ∀ t ∈ S, 0 ≤ w t) : ∫ t, f t ∂target S w = ∑ t ∈ S, w t * f t :=
    LostPrinciple.masses_integral hw f
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ S, ε * w t < w' t := by
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t ∈ S, ε * w t < w' t := by
      refine (Filter.eventually_all_finset S).mpr fun t ht => ?_
      have c : Continuous fun ε : ℝ => ε * w t := by fun_prop
      have := (c.tendsto 0).eventually (gt_mem_nhds (by
        rw [zero_mul]; exact hw' t (sub ht)))
      exact this.filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  let v (t : Orbits G Ω) : ℝ := w' t - if t ∈ S then ε * w t else 0
  have hv : ∀ t ∈ S', 0 ≤ v t := fun t ht => by
    simp only [v]; split_ifs with c
    · exact (sub_pos.mpr (hε t c)).le
    · rw [sub_zero]; exact (hw' t ht).le
  have split (f : Orbits G Ω → ℝ) : ∑ t ∈ S', v t * f t =
      ∑ t ∈ S', w' t * f t - ε * ∑ t ∈ S, w t * f t := by
    have : ∑ t ∈ S, w t * f t = ∑ t ∈ S', if t ∈ S then w t * f t else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
    rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [v]; split_ifs <;> ring
  let ρ := target S' v + ENNReal.ofReal ε • ν
  have fv : IsFiniteMeasure (target S' v) := by
    rw [target_mix]; unfold LostTypical.mix
    refine ⟨?_⟩
    simp only [FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
      mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  have fe : IsFiniteMeasure (ENNReal.ofReal ε • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  have int (f : C(Orbits G Ω, ℝ)) : ∫ t, f t ∂ρ = ∑ t ∈ S', v t * f t + ε * ∫ t, f t ∂ν := by
    rw [integral_add_measure (LostPrinciple.integrable f _) (LostPrinciple.integrable f _),
      fin f S' v hv, integral_smul_measure, ENNReal.toReal_ofReal ε0.le, smul_eq_mul]
  have pρ : IsProbabilityMeasure ρ := by
    have fρ : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (_ + _))
    have := int 1
    rw [split] at this
    simp only [ContinuousMap.one_apply, mul_one, tw, tw', integral_const, smul_eq_mul,
      probReal_univ] at this
    refine ⟨?_⟩
    have e : ρ.real Set.univ = 1 := by linarith
    rwa [Measure.real, ENNReal.toReal_eq_one_iff] at e
  have e : ρ = target S' w' := h ρ pρ fun f hf => by
    rw [int, split, k f hf, fin f S w fun t ht => (hw t ht).le, fin f S' w' fun t ht => (hw' t ht).le]
    ring
  have wsum : target S' w' = target S' v + ENNReal.ofReal ε • target S w := by
    have h1 : ENNReal.ofReal ε • target S w =
        ∑ t ∈ S', (if t ∈ S then ENNReal.ofReal (ε * w t) else 0) • Measure.dirac t := by
      rw [target, Finset.smul_sum]
      have : ∑ t ∈ S', (if t ∈ S then ENNReal.ofReal (ε * w t) else 0) • Measure.dirac t =
          ∑ t ∈ S', if t ∈ S then ENNReal.ofReal (ε * w t) • Measure.dirac t else
            (0 : Measure (Orbits G Ω)) :=
        Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
      rw [this, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_smul, ENNReal.ofReal_mul ε0.le]
    rw [h1, target, target, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← add_smul]
    congr 1
    split_ifs with c
    · rw [← ENNReal.ofReal_add (hv t ht) (mul_nonneg ε0.le (hw t c).le)]
      simp [v, c]
    · simp [v, c]
  rw [wsum] at e
  ext B hB
  have := congrArg (fun m : Measure (Orbits G Ω) => m B) e
  simp only [ρ, Measure.add_apply, Measure.smul_apply, smul_eq_mul] at this
  have h1 := (ENNReal.add_right_inj (measure_ne_top _ B)).mp this
  exact (ENNReal.mul_right_inj (by simpa using ε0) ENNReal.ofReal_ne_top).mp h1

theorem least_subset {S S' : Finset (Orbits G Ω)} (sub : S ⊆ S') {w w' : Orbits G Ω → ℝ}
    (hw : ∀ t ∈ S, 0 < w t) (tw : ∑ t ∈ S, w t = 1) (hw' : ∀ t ∈ S', 0 < w' t)
    (tw' : ∑ t ∈ S', w' t = 1) : least (target S w) ≤ least (target S' w') :=
  le_iInf₂ fun n hn => iInf₂_le n (certain_subset sub hw tw hw' tw' hn)

theorem not_certain {S : Finset (Orbits G Ω)} {w : Orbits G Ω → ℝ}
    (hw : ∀ t ∈ S, 0 < w t) (tw : ∑ t ∈ S, w t = 1) {n : ℕ} (z : Orbits G Ω) (hz : z ∉ S)
    (H : ∀ f ∈ shown G Ω n, (∀ t, 0 ≤ f t) → (∀ t ∈ S, f t = 0) → f = 0) :
    (n : ℕ∞) < least (target S w) := by
  have tw1 : ∑ t : S, w t.1 = 1 := by rw [← tw]; exact Finset.sum_coe_sort S w
  have no : ¬ certain n (target S w) := by
    intro k
    have := (shown_report G Ω).finite n
    obtain ⟨ν, hν, ne, e⟩ := LostTypical.confused (A := shown G Ω n)
      ((shown_report G Ω).mono (Nat.zero_le n) (shown_report G Ω).one) Set.univ
      (fun t : S => t.1) (fun _ => trivial) (w := fun t => w t.1) (fun t => hw t t.2) tw1
      (fun f hf h1 h2 t _ => by
        rw [H f hf (fun t => h1 t trivial) fun t ht => h2 ⟨t, ht⟩]; rfl) (z := z) trivial
      fun i hi => hz (hi ▸ i.2)
    rw [← target_mix] at ne e
    exact ne (k ν hν e)
  have : ((n+1 : ℕ) : ℕ∞) ≤ least (target S w) := by
    refine le_iInf₂ fun m hm => Nat.cast_le.mpr ?_
    by_contra c
    exact no (certain_mono (by omega) hm)
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) this

theorem is_certain {S : Finset (Orbits G Ω)} {w : Orbits G Ω → ℝ}
    (hw : ∀ t ∈ S, 0 < w t) (tw : ∑ t ∈ S, w t = 1) {n : ℕ} {f : C(Orbits G Ω, ℝ)}
    (hf : f ∈ shown G Ω n) (pos : ∀ t, 0 ≤ f t) (zero : ∀ t, f t = 0 ↔ t ∈ S)
    (ind : ∀ v : Orbits G Ω → ℝ, ∃ g ∈ shown G Ω n, ∀ t ∈ S, g t = v t) :
    least (target S w) ≤ n := by
  have tw1 : ∑ t : S, w t.1 = 1 := by rw [← tw]; exact Finset.sum_coe_sort S w
  refine iInf₂_le n fun ν hν k => ?_
  have := hν
  rw [target_mix] at k ⊢
  refine LostTypical.identified (ν := ν) (fun t : S => t.1) (fun t => hw t t.2) tw1 hf pos
    (fun t => (zero t).trans ⟨fun h => ⟨⟨t, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩) (fun i => ?_) k
  obtain ⟨g, hg, e⟩ := ind fun t => if t = i.1 then 1 else 0
  exact ⟨g, hg, by rw [e _ i.2, if_pos rfl], fun j hj => by rw [e _ j.2, if_neg hj]⟩

end

/-- A finite group leaves infinitely many orbits. -/
theorem exists_orbit [Finite G] (hr : 1 ≤ r) (hΩ : (interior Ω).Nonempty)
    (S : Finset (Orbits G Ω)) : ∃ z : Orbits G Ω, z ∉ S := by
  by_contra! H
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have cover : interior Ω ⊆ ⋃ t : S, ⋃ g : G, {g.1 (Quotient.out t.1).1} := by
    intro x hx
    have := H (orbitOf G Ω ⟨x, interior_subset hx⟩)
    obtain ⟨g, hg, e⟩ : ∃ g ∈ G, g (Quotient.out (orbitOf G Ω ⟨x, interior_subset hx⟩)).1 = x :=
      Quotient.exact (Quotient.out_eq (orbitOf G Ω ⟨x, interior_subset hx⟩))
    exact Set.mem_iUnion.mpr ⟨⟨_, this⟩, Set.mem_iUnion.mpr ⟨⟨g, hg⟩, e.symm⟩⟩
  refine (isOpen_interior.measure_pos volume hΩ).ne' (measure_mono_null cover ?_)
  exact measure_iUnion_null fun t => measure_iUnion_null fun g => measure_singleton _

theorem orbits_t2 [Finite G] : T2Space (Orbits G Ω) := by
  refine ⟨fun x y h => ?_⟩
  obtain ⟨p, rfl⟩ := orbitOf_surjective G Ω x
  obtain ⟨q, rfl⟩ := orbitOf_surjective G Ω y
  obtain ⟨P, iP, nP⟩ := finite_separates (W := G) p.1 q.1 fun ⟨g, hg, k⟩ => h (Quotient.sound ⟨g, hg, k⟩)
  obtain ⟨u, v, hu, hv, xu, yv, d⟩ := t2_separation nP
  let f := onOrbits G Ω P iP
  exact ⟨f ⁻¹' u, f ⁻¹' v, hu.preimage f.continuous, hv.preimage f.continuous, xu, yv, d.preimage f⟩

theorem monotone [Finite G] (compact : IsCompact Ω) {S S' : Finset (Orbits G Ω)} (sub : S ⊆ S')
    {w w' : Orbits G Ω → ℝ} (hw : ∀ t ∈ S, 0 < w t) (tw : ∑ t ∈ S, w t = 1)
    (hw' : ∀ t ∈ S', 0 < w' t) (tw' : ∑ t ∈ S', w' t = 1) :
    least (target S w) ≤ least (target S' w') := by
  have := orbits_t2 (G := G) (Ω := Ω)
  have := orbits_compact G Ω compact
  have : BorelSpace (Orbits G Ω) := ⟨rfl⟩
  exact least_subset sub hw tw hw' tw'

theorem more_than [Finite G] (hr : 1 ≤ r) (compact : IsCompact Ω) (inner : (interior Ω).Nonempty)
    {S : Finset (Orbits G Ω)} {w : Orbits G Ω → ℝ} (hw : ∀ t ∈ S, 0 < w t)
    (tw : ∑ t ∈ S, w t = 1) (n : ℕ)
    (H : ∀ f ∈ shown G Ω n, (∀ t, 0 ≤ f t) → (∀ t ∈ S, f t = 0) → f = 0) :
    (n : ℕ∞) < least (target S w) := by
  have := orbits_t2 (G := G) (Ω := Ω)
  have := orbits_compact G Ω compact
  have : BorelSpace (Orbits G Ω) := ⟨rfl⟩
  obtain ⟨z, hz⟩ := exists_orbit hr inner S
  exact not_certain hw tw z hz H

theorem at_most [Finite G] (compact : IsCompact Ω) {S : Finset (Orbits G Ω)}
    {w : Orbits G Ω → ℝ} (hw : ∀ t ∈ S, 0 < w t) (tw : ∑ t ∈ S, w t = 1) (n : ℕ)
    {f : C(Orbits G Ω, ℝ)} (hf : f ∈ shown G Ω n) (pos : ∀ t, 0 ≤ f t)
    (zero : ∀ t, f t = 0 ↔ t ∈ S)
    (independent : ∀ v : Orbits G Ω → ℝ, ∃ g ∈ shown G Ω n, ∀ t ∈ S, g t = v t) :
    least (target S w) ≤ n := by
  have := orbits_t2 (G := G) (Ω := Ω)
  have := orbits_compact G Ω compact
  have : BorelSpace (Orbits G Ω) := ⟨rfl⟩
  exact is_certain hw tw hf pos zero independent

end FiniteMath.LostRandom
