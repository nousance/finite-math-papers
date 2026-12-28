module

public import Review.LostBothProof.Chart

@[expose] public section

/-!
# Group sizes that identify a mixture, in linear coordinates
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical Topology
namespace FiniteMath.LostBoth
open LostTypes LostRandom LostTypical

variable {r h : ℕ} {G : Subgroup (Equiv.Perm (Fin (r+1)))}

theorem upper {n : ℕ} (p : Fin h → Simplex (Fin (r+1))) {w : Fin h → ℝ} (hw : ∀ i, 0 < w i)
    (tw : ∑ i, w i = 1) {F : Poly r} (hF : F ∈ fixed (linear G) n)
    (pos : ∀ z ∈ body r, 0 ≤ MvPolynomial.eval z F)
    (zero : ∀ z ∈ body r, MvPolynomial.eval z F = 0 ↔ ∃ j, ∃ g ∈ linear G, z = g (flat (p j).1))
    (dis : Function.Injective fun j => typeOf G (p j))
    (sep : ∀ v : Fin h → ℝ, ∃ Q ∈ fixed (linear G) n, ∀ j, MvPolynomial.eval (flat (p j).1) Q = v j) :
    identifies G n (blend G p w) := by
  have : IsProbabilityMeasure (blend G p w) := mix_law _ hw tw
  refine identifies_iff.mpr fun ν hν k => ?_
  obtain ⟨f, hf, ef⟩ := to_shown hF
  refine identified (fun i => typeOf G (p i)) hw tw hf (fun t => ?_) (fun t => ?_) (fun i => ?_) k
  · obtain ⟨q, rfl⟩ := typeOf_surjective _ t
    rw [ef]; exact pos _ (flat_body q)
  · obtain ⟨q, rfl⟩ := typeOf_surjective _ t
    rw [ef, zero _ (flat_body q)]
    exact exists_congr fun i => same_type.symm.trans eq_comm
  · obtain ⟨g, hg, e⟩ := sep fun j => if j = i then 1 else 0
    obtain ⟨g', hg', eg⟩ := to_shown hg
    refine ⟨g', hg', by rw [eg, e, ite_eq_left rfl], fun j hj => ?_⟩
    rw [eg, e, ite_eq_right fun k => hj (by rw [k])]

theorem exists_other (hr : 1 ≤ r) (p : Fin h → Simplex (Fin (r+1))) :
    ∃ z : Simplex (Fin (r+1)), ∀ i, typeOf G z ≠ typeOf G (p i) := by
  obtain ⟨z, hz⟩ := exists_orbit (G := linear G) (Ω := body r) hr ⟨0, body_center⟩
    (univ.image fun i => LostOrbits.orbitOf (linear G) (body r) ⟨flat (p i).1, flat_body (p i)⟩)
  obtain ⟨u, rfl⟩ := LostOrbits.orbitOf_surjective _ _ z
  refine ⟨ofBody u.2, fun i e => hz ?_⟩
  obtain ⟨g, hg, k⟩ := same_type.mp e.symm
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Quotient.sound ⟨g, hg, ?_⟩⟩
  rw [← k]
  exact flat_chart u.1

theorem lower (hr : 1 ≤ r) {n : ℕ} (p : Fin h → Simplex (Fin (r+1))) {w : Fin h → ℝ}
    (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1)
    (H : ∀ f ∈ fixed (linear G) n, (∀ z ∈ body r, 0 ≤ MvPolynomial.eval z f) →
      (∀ i, MvPolynomial.eval (flat (p i).1) f = 0) → f = 0) :
    ¬ identifies G n (blend G p w) := by
  have : IsProbabilityMeasure (blend G p w) := mix_law _ hw tw
  intro k
  rw [identifies_iff] at k
  have fin := (shown_report G).finite n
  obtain ⟨z, nz⟩ := exists_other (G := G) hr p
  obtain ⟨ν, hν, ne, e⟩ := confused (A := shown G n)
    ((shown_report G).mono (Nat.zero_le n) (shown_report G).one) Set.univ
    (fun i => typeOf G (p i)) (fun i => trivial) hw tw (by
      rintro f hf h1 h2 t -
      obtain ⟨g, hg, eg⟩ := of_shown hf
      obtain ⟨q, rfl⟩ := typeOf_surjective _ t
      rw [eg, H g hg (fun z hz => ?_) (fun i => by rw [← eg]; exact h2 i), map_zero]
      have := h1 (typeOf G (ofBody hz)) trivial
      rwa [eg, show flat (ofBody hz).1 = z from flat_chart z] at this) trivial nz
  exact ne (k ν hν e)

/-- More atoms need at least as large groups. -/
theorem identifies_sub {k n : ℕ} (p : Fin (h+k) → Simplex (Fin (r+1))) {w : Fin h → ℝ}
    (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1) {w' : Fin (h+k) → ℝ} (hw' : ∀ i, 0 < w' i)
    (tw' : ∑ i, w' i = 1) (H : identifies G n (blend G p w')) :
    identifies G n (blend G (fun i => p (Fin.castAdd k i)) w) := by
  have p1 : IsProbabilityMeasure (blend G p w') := mix_law _ hw' tw'
  have p2 : IsProbabilityMeasure (blend G (fun i => p (Fin.castAdd k i)) w) := mix_law _ hw tw
  rw [identifies_iff] at H ⊢
  intro ν hν e
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε * w i < w' (Fin.castAdd k i) := by
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ε * w i < w' (Fin.castAdd k i) := by
      refine Filter.eventually_all.mpr fun i => ?_
      have c : Continuous fun ε : ℝ => ε * w i := by fun_prop
      have := (c.tendsto 0).eventually (gt_mem_nhds (by rw [zero_mul]; exact hw' (Fin.castAdd k i)))
      exact this.filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  let ρ : Measure (Types G) := ∑ i, ENNReal.ofReal (w' (Fin.castAdd k i) - ε * w i) •
      Measure.dirac (typeOf G (p (Fin.castAdd k i))) +
    ∑ i, ENNReal.ofReal (w' (Fin.natAdd h i)) • Measure.dirac (typeOf G (p (Fin.natAdd h i)))
  have split : blend G p w' =
      ENNReal.ofReal ε • blend G (fun i => p (Fin.castAdd k i)) w + ρ := by
    simp only [blend, mix, ρ]
    rw [Fin.sum_univ_add, ← add_assoc, Finset.smul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← add_smul, ← ENNReal.ofReal_mul ε0.le,
      ← ENNReal.ofReal_add (mul_nonneg ε0.le (hw i).le) (sub_pos.mpr (hε i)).le]
    congr 2; ring
  have fρ : IsFiniteMeasure ρ := by
    refine isFiniteMeasure_of_le (blend G p w') ?_
    rw [split]
    exact Measure.le_add_left le_rfl
  have fe : IsFiniteMeasure (ENNReal.ofReal ε • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  have fb : IsFiniteMeasure (ENNReal.ofReal ε • blend G (fun i => p (Fin.castAdd k i)) w) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have pν : IsProbabilityMeasure (ENNReal.ofReal ε • ν + ρ) := ⟨by
    rw [← p1.measure_univ, split]
    simp⟩
  have same := H _ pν fun f hf => by
    rw [split, integral_add_measure (LostPrinciple.integrable f (ENNReal.ofReal ε • ν))
        (LostPrinciple.integrable f ρ),
      integral_add_measure (LostPrinciple.integrable f
        (ENNReal.ofReal ε • blend G (fun i => p (Fin.castAdd k i)) w)) (LostPrinciple.integrable f ρ),
      integral_smul_measure, integral_smul_measure, e f hf]
  rw [split] at same
  ext B hB
  have := congrArg (fun m : Measure (Types G) => m B) same
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] at this
  have h1 := (ENNReal.add_left_inj (measure_ne_top _ B)).mp this
  exact (ENNReal.mul_right_inj (by simpa using ε0) ENNReal.ofReal_ne_top).mp h1

theorem size_sub {k : ℕ} (p : Fin (h+k) → Simplex (Fin (r+1))) {w : Fin h → ℝ}
    (hw : ∀ i, 0 < w i) (tw : ∑ i, w i = 1) {w' : Fin (h+k) → ℝ} (hw' : ∀ i, 0 < w' i)
    (tw' : ∑ i, w' i = 1) :
    size G (blend G (fun i => p (Fin.castAdd k i)) w) ≤ size G (blend G p w') :=
  le_iInf₂ fun n hn => iInf₂_le (f := fun (n : ℕ) (_ : identifies G n (blend G (fun i => p (Fin.castAdd k i)) w)) =>
    (n : ℕ∞)) n (identifies_sub p hw tw hw' tw' hn)

/-! ## Random types -/

variable {P : Measure (Simplex (Fin (r+1)))}

theorem first_map [IsProbabilityMeasure P] (h k : ℕ) :
    MeasurePreserving (fun (p : Fin (h+k) → Simplex (Fin (r+1))) i => p (Fin.castAdd k i))
      (Measure.pi fun _ => P) (Measure.pi fun _ => P) := by
  have m : Measurable fun (p : Fin (h+k) → Simplex (Fin (r+1))) i => p (Fin.castAdd k i) := by fun_prop
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  have : (fun (p : Fin (h+k) → Simplex (Fin (r+1))) i => p (Fin.castAdd k i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Fin.addCases (motive := fun _ => Set (Simplex (Fin (r+1)))) s fun _ => Set.univ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro H i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using H i
      · simp
    · intro H i
      simpa using H (Fin.castAdd k i)
  rw [this, Measure.pi_pi, Fin.prod_univ_add]
  simp

theorem generic_flat [IsProbabilityMeasure P] (hP : hasDensity P)
    {R : MvPolynomial (Fin h × Fin r) ℝ} (hR : R ≠ 0) :
    ∀ᵐ p ∂Measure.pi (fun _ : Fin h => P),
      MvPolynomial.eval (fun x => flat (p x.1).1 x.2) R ≠ 0 := by
  obtain ⟨z, hz⟩ : ∃ z, MvPolynomial.eval z R ≠ 0 := by
    by_contra! H
    exact hR (MvPolynomial.funext fun z => by simpa using H z)
  let Q : MvPolynomial (Fin h × Fin (r+1)) ℝ := MvPolynomial.aeval (fun x : Fin h × Fin r =>
    MvPolynomial.X (x.1, x.2.castSucc) - MvPolynomial.C (1/((r:ℝ)+1))) R
  have ev (q : Fin h → Fin (r+1) → ℝ) : MvPolynomial.eval (fun x => q x.1 x.2) Q =
      MvPolynomial.eval (fun x => flat (q x.1) x.2) R := by
    rw [subst_eval]; simp [flat]
  have := generic hP Q (fun j => chart fun i => z (j, i)) (fun j => chart_sum _) (by
    refine (ev fun j => chart fun i => z (j, i)).trans_ne ?_
    simp only [flat_chart]; exact hz)
  exact this.mono fun p hp => by rwa [ev fun j => (p j).1] at hp

theorem flats_cont : Continuous fun (p : Fin h → Simplex (Fin (r+1))) j => flat (p j).1 :=
  continuous_pi fun j => flat_cont.comp (coe_continuous.comp (continuous_apply j))

theorem positive_flat [IsProbabilityMeasure P] (hP : positiveDensity P) {x : Fin h → Fin r → ℝ}
    (hx : ∀ j, x j ∈ interior (body r)) {Φ : (Fin h → Fin r → ℝ) → Prop} (H : ∀ᶠ y in 𝓝 x, Φ y) :
    Measure.pi (fun _ : Fin h => P) {p | Φ fun j => flat (p j).1} ≠ 0 := by
  refine positive_open hP (fun j => ofBody (interior_subset (hx j))) (fun j => body_pos (hx j)) ?_
  refine flats_cont.continuousAt.eventually ?_
  simp only [ofBody, flat_chart]
  exact H

end FiniteMath.LostBoth
