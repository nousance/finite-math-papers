module

public import Review.LostSharpProof.Sharp

@[expose] public section

/-!
# Two mixtures whose reports are hard to tell apart bound the risk from below
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace LostRisk
open LostTypes LostSharp

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

/-- The least worst expected error over all estimators, for N reports of size n. -/
def risk (G : Subgroup (Equiv.Perm ι)) (h n N : ℕ) : ℝ≥0∞ :=
  ⨅ (T : (Fin N → Quotient (reportSetoid G n)) → Measure (Types G))
    (_ : ∀ d, IsProbabilityMeasure (T d)),
    ⨆ (μ : Measure (Types G)) (_ : IsProbabilityMeasure μ ∧ LostPrinciple.atMost h μ),
      ∑ d : Fin N → Quotient (reportSetoid G n),
        ENNReal.ofReal (∏ j, ∫ t, chance G (d j).out t ∂μ) * wasserstein G (T d) μ

/-! ## Lipschitz functions -/

theorem dist_continuous (s : Types G) : Continuous fun t => typeDist G t s := by
  have q : Continuous fun p : Simplex ι => typeDist G (typeOf G p) s := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have c : Continuous fun q : Simplex ι => dist q.1 p.1 := coe_continuous.dist continuous_const
    have c0 := c.tendsto p
    rw [dist_self] at c0
    refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) c0
    have h1 := typeDist_triangle (typeOf G q) (typeOf G p) s
    have h2 := typeDist_triangle (typeOf G p) (typeOf G q) s
    have h3 := typeDist_le (G := G) q p
    have h4 := typeDist_le (G := G) p q
    rw [dist_comm p.1 q.1] at h4
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  exact isQuotientMap_quot_mk.continuous_iff.mpr q

theorem coupling_ge {τ μ : Measure (Types G)} [IsProbabilityMeasure τ] [IsProbabilityMeasure μ]
    (φ : C(Types G, ℝ)) (hφ : ∀ s t, φ s - φ t ≤ typeDist G s t) :
    ENNReal.ofReal |∫ t, φ t ∂τ - ∫ t, φ t ∂μ| ≤ wasserstein G τ μ := by
  refine le_iInf₂ fun π hπ => ?_
  have pπ : IsProbabilityMeasure π := ⟨by
    rw [← measure_univ (μ := τ), ← hπ.1, Measure.map_apply measurable_fst MeasurableSet.univ]
    rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ t, |φ t| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_range φ.continuous).isBounded.exists_norm_le
    exact ⟨B, fun t => hB _ ⟨t, rfl⟩⟩
  have m1 : AEStronglyMeasurable (fun z : Types G × Types G => φ z.1) π :=
    (φ.continuous.measurable.comp measurable_fst).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun z : Types G × Types G => φ z.2) π :=
    (φ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  have i1 : Integrable (fun z : Types G × Types G => φ z.1) π :=
    .of_bound m1 B (.of_forall fun z => hB _)
  have i2 : Integrable (fun z : Types G × Types G => φ z.2) π :=
    .of_bound m2 B (.of_forall fun z => hB _)
  have e1 : ∫ t, φ t ∂τ = ∫ z, φ z.1 ∂π := by
    rw [← hπ.1, integral_map measurable_fst.aemeasurable
      φ.continuous.measurable.aestronglyMeasurable]
  have e2 : ∫ t, φ t ∂μ = ∫ z, φ z.2 ∂π := by
    rw [← hπ.2, integral_map measurable_snd.aemeasurable
      φ.continuous.measurable.aestronglyMeasurable]
  rw [e1, e2, ← integral_sub i1 i2]
  refine (ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)).trans ?_
  have i3 : Integrable (fun z : Types G × Types G => |φ z.1 - φ z.2|) π := (i1.sub i2).abs
  rw [ofReal_integral_eq_lintegral_ofReal i3 (.of_forall fun z => abs_nonneg _)]
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_, hφ _ _⟩)
  have := hφ z.2 z.1
  rw [typeDist_comm] at this
  linarith

/-! ## Affinity -/

/-- Affinity of the report laws. -/
def affinity (G : Subgroup (Equiv.Perm ι)) (n : ℕ) (μ ν : Measure (Types G)) : ℝ :=
  ∑ r : Quotient (reportSetoid G n),
    √((∫ t, chance G r.out t ∂μ) * ∫ t, chance G r.out t ∂ν)

/-- Sums over reports as sums over results of the trials. -/
theorem class_sum {n : ℕ} (f : (Fin n → ι) → ℝ) (hf : ∀ x y, alike G x y → f x = f y) :
    ∑ x, f x / size G x = ∑ r : Quotient (reportSetoid G n), f r.out := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun x => (Quotient.mk (reportSetoid G n) x))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have al {x : Fin n → ι} (h : Quotient.mk (reportSetoid G n) x = r) : alike G r.out x :=
    Quotient.exact (r.out_eq.trans h.symm)
  have sz {x : Fin n → ι} (h : alike G r.out x) : size G x = size G r.out := by
    unfold size
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun k => (reportSetoid G n).iseqv.trans h k,
      fun k => (reportSetoid G n).iseqv.trans ((reportSetoid G n).iseqv.symm h) k⟩
  have c : (univ.filter fun x : Fin n → ι => Quotient.mk (reportSetoid G n) x = r) =
      univ.filter fun x => alike G r.out x := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨al, fun h => (Quotient.sound h).symm.trans r.out_eq⟩
  rw [Finset.sum_congr rfl fun x hx => by
    have h := al (Finset.mem_filter.mp hx).2
    rw [sz h, ← hf _ _ h]]
  rw [Finset.sum_const, c]
  change size G r.out • _ = _
  have sp : (0:ℝ) < size G r.out := by exact_mod_cast size_pos G r.out
  rw [nsmul_eq_mul]
  field_simp

/-- Probability of one result of the trials after a random renaming. -/
def blurred (μ : Measure (Types G)) {n : ℕ} (x : Fin n → ι) : ℝ :=
  (∫ t, averageT G x t ∂μ) / Fintype.card G

theorem blurred_eq (μ : Measure (Types G)) {n : ℕ} (x : Fin n → ι) :
    blurred μ x = (∫ t, chance G x t ∂μ) / size G x := by
  have cg : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [blurred, averageT_eq, integral_const_mul]
  field_simp

theorem chance_nonneg {n : ℕ} (x : Fin n → ι) (t : Types G) : 0 ≤ chance G x t := by
  obtain ⟨p, rfl⟩ := typeOf_surjective G t
  exact Finset.sum_nonneg fun y _ => Finset.prod_nonneg fun j _ => p.2.1 _

theorem report_nonneg (μ : Measure (Types G)) {n : ℕ} (x : Fin n → ι) :
    0 ≤ ∫ t, chance G x t ∂μ := integral_nonneg fun t => chance_nonneg x t

theorem blurred_nonneg (μ : Measure (Types G)) {n : ℕ} (x : Fin n → ι) : 0 ≤ blurred μ x := by
  rw [blurred_eq]
  exact div_nonneg (report_nonneg _ _) (Nat.cast_nonneg _)

theorem report_alike (μ : Measure (Types G)) {n : ℕ} {x y : Fin n → ι} (h : alike G x y) :
    ∫ t, chance G x t ∂μ = ∫ t, chance G y t ∂μ := by simp only [chance_alike h]

theorem affinity_eq (n : ℕ) (μ ν : Measure (Types G)) :
    affinity G n μ ν = ∑ x : Fin n → ι, √(blurred μ x * blurred ν x) := by
  unfold affinity
  rw [← class_sum (fun x => √((∫ t, chance G x t ∂μ) * ∫ t, chance G x t ∂ν))
    fun x y h => by rw [report_alike μ h, report_alike ν h]]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [blurred_eq, blurred_eq, div_mul_div_comm, Real.sqrt_div' _ (mul_self_nonneg _),
    Real.sqrt_mul_self (Nat.cast_nonneg _)]

theorem blurred_total (n : ℕ) (μ : Measure (Types G)) [IsProbabilityMeasure μ] :
    ∑ x : Fin n → ι, blurred μ x = 1 := by
  have cg : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [blurred]
  rw [← Finset.sum_div, ← integral_finsetSum _ fun x _ => LostPrinciple.integrable _ μ]
  have e (t : Types G) : ∑ x : Fin n → ι, averageT G x t = Fintype.card G := by
    obtain ⟨p, rfl⟩ := typeOf_surjective G t
    simp only [averageT, onTypes_apply, LostTypes.average]
    rw [Finset.sum_comm]
    have (σ : G) : ∑ x : Fin n → ι, ∏ j, p.1 (σ.1 (x j)) = 1 := by
      rw [sum_words fun i => p.1 (σ.1 i), Equiv.sum_comp σ.1 p.1, p.2.2, one_pow]
    simp [this]
  simp only [e, integral_const, probReal_univ, one_smul]
  exact div_self cg

theorem report_total (n : ℕ) (μ : Measure (Types G)) [IsProbabilityMeasure μ] :
    ∑ r : Quotient (reportSetoid G n), ∫ t, chance G r.out t ∂μ = 1 := by
  rw [← class_sum (fun x => ∫ t, chance G x t ∂μ) fun x y h => report_alike μ h,
    ← blurred_total n μ]
  exact Finset.sum_congr rfl fun x _ => (blurred_eq μ x).symm

/-- The common part of two product laws. -/
theorem common_part {R : Type*} [Fintype R] {p q : R → ℝ} (p0 : ∀ r, 0 ≤ p r) (q0 : ∀ r, 0 ≤ q r)
    (p1 : ∑ r, p r = 1) (q1 : ∑ r, q r = 1) {N : ℕ} (hN : 1 ≤ N)
    (h : 1 - 1/(4*N) ≤ ∑ r, √(p r * q r)) :
    1/4 ≤ ∑ d : Fin N → R, min (∏ j, p (d j)) (∏ j, q (d j)) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have P0 (d : Fin N → R) : 0 ≤ ∏ j, p (d j) := Finset.prod_nonneg fun _ _ => p0 _
  have Q0 (d : Fin N → R) : 0 ≤ ∏ j, q (d j) := Finset.prod_nonneg fun _ _ => q0 _
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun d : Fin N → R => ∏ j, √(p (d j) * q (d j)))
    (f := fun d => min (∏ j, p (d j)) (∏ j, q (d j)))
    (g := fun d => (∏ j, p (d j)) + ∏ j, q (d j)) (fun d _ => le_min (P0 d) (Q0 d))
    (fun d _ => add_nonneg (P0 d) (Q0 d)) fun d _ => by
      rw [← Finset.prod_pow, Finset.prod_congr rfl fun j _ => Real.sq_sqrt (mul_nonneg (p0 _) (q0 _)),
        Finset.prod_mul_distrib]
      rcases le_total (∏ j, p (d j)) (∏ j, q (d j)) with k | k
      · rw [min_eq_left k]
        exact mul_le_mul_of_nonneg_left (by linarith [P0 d]) (P0 d)
      · rw [min_eq_right k, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [Q0 d]) (Q0 d)
  rw [Finset.sum_add_distrib, sum_words, sum_words, sum_words fun r => √(p r * q r), p1, q1, one_pow,
    ← pow_mul] at cs
  have small : (1:ℝ)/(4*N) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have b := one_add_mul_le_pow (a := -(1/(4*(N:ℝ)))) (by linarith) (N*2)
  have e : (1:ℝ) + ((N*2 : ℕ):ℝ) * -(1/(4*(N:ℝ))) = 1/2 := by push_cast; field_simp; norm_num
  rw [e] at b
  have := pow_le_pow_left₀ (by linarith) h (N*2)
  rw [sub_eq_add_neg] at this
  linarith

/-- Two mixtures on which a Lipschitz function has different means. -/
theorem two_points {h n N : ℕ} (hN : 1 ≤ N) {μ ν : Measure (Types G)} (pμ : IsProbabilityMeasure μ)
    (pν : IsProbabilityMeasure ν) (aμ : LostPrinciple.atMost h μ) (aν : LostPrinciple.atMost h ν)
    (φ : C(Types G, ℝ)) (hφ : ∀ s t, φ s - φ t ≤ typeDist G s t)
    (aff : 1 - 1/(4*N) ≤ affinity G n μ ν) :
    ENNReal.ofReal (|∫ t, φ t ∂μ - ∫ t, φ t ∂ν| / 8) ≤ risk G h n N := by
  refine le_iInf₂ fun T hT => ?_
  set w := |∫ t, φ t ∂μ - ∫ t, φ t ∂ν| with hw
  set E : Measure (Types G) → ℝ≥0∞ := fun μ => ∑ d : Fin N → Quotient (reportSetoid G n),
    ENNReal.ofReal (∏ j, ∫ t, chance G (d j).out t ∂μ) * wasserstein G (T d) μ with hE
  have two : ENNReal.ofReal (w/4) ≤ E μ + E ν := by
    have c := common_part (fun r : Quotient (reportSetoid G n) => report_nonneg μ r.out)
      (fun r => report_nonneg ν r.out) (report_total n μ) (report_total n ν) hN aff
    have w0 : 0 ≤ w := abs_nonneg _
    calc ENNReal.ofReal (w/4) ≤ ENNReal.ofReal (∑ d : Fin N → Quotient (reportSetoid G n),
          min (∏ j, ∫ t, chance G (d j).out t ∂μ) (∏ j, ∫ t, chance G (d j).out t ∂ν) * w) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.sum_mul]
          have := mul_le_mul_of_nonneg_right c w0
          linarith
      _ = ∑ d : Fin N → Quotient (reportSetoid G n),
          ENNReal.ofReal (min (∏ j, ∫ t, chance G (d j).out t ∂μ)
            (∏ j, ∫ t, chance G (d j).out t ∂ν)) * ENNReal.ofReal w := by
          have m0 (d : Fin N → Quotient (reportSetoid G n)) :
              0 ≤ min (∏ j, ∫ t, chance G (d j).out t ∂μ) (∏ j, ∫ t, chance G (d j).out t ∂ν) :=
            le_min (Finset.prod_nonneg fun _ _ => report_nonneg _ _)
              (Finset.prod_nonneg fun _ _ => report_nonneg _ _)
          rw [ENNReal.ofReal_sum_of_nonneg fun d _ => mul_nonneg (m0 d) w0]
          exact Finset.sum_congr rfl fun d _ => ENNReal.ofReal_mul (m0 d)
      _ ≤ _ := by
          rw [hE, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun d _ => ?_
          have := hT d
          have tri : ENNReal.ofReal w ≤ wasserstein G (T d) μ + wasserstein G (T d) ν := by
            refine le_trans ?_ (add_le_add (coupling_ge φ hφ) (coupling_ge φ hφ))
            rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := abs_sub_le (∫ t, φ t ∂μ) (∫ t, φ t ∂T d) (∫ t, φ t ∂ν)
            rwa [abs_sub_comm (∫ t, φ t ∂μ) (∫ t, φ t ∂T d)] at this
          refine (mul_le_mul_right tri _).trans ?_
          rw [mul_add]
          exact add_le_add
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _)
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _)
  have s1 : E μ ≤ ⨆ (μ : Measure (Types G))
      (_ : IsProbabilityMeasure μ ∧ LostPrinciple.atMost h μ), E μ := le_iSup₂_of_le μ ⟨pμ, aμ⟩ le_rfl
  have s2 : E ν ≤ ⨆ (μ : Measure (Types G))
      (_ : IsProbabilityMeasure μ ∧ LostPrinciple.atMost h μ), E μ := le_iSup₂_of_le ν ⟨pν, aν⟩ le_rfl
  have two' := two.trans (add_le_add s1 s2)
  rw [← two_mul] at two'
  have e : ENNReal.ofReal (w/4) = 2 * ENNReal.ofReal (w/8) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [e] at two'
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp two'

end LostRisk
