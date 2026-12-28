module

public import Review.LostBudgetProof.Equal

@[expose] public section

/-!
# Groups of several sizes: two mixtures that are hard to tell apart
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostBudget
open LostSample LostTypes LostRisk LostStable LostMove LostFit LostSharp

variable {ι : Type*} [Fintype ι] {G : Subgroup (Equiv.Perm ι)}

/-- The least worst expected error for groups of the sizes l 0, …, l (k-1). -/
def riskList (G : Subgroup (Equiv.Perm ι)) (h : ℕ) {k : ℕ} (l : Fin k → ℕ) : ℝ≥0∞ :=
  ⨅ (T : (∀ i, Quotient (reportSetoid G (l i))) → Measure (Types G))
    (_ : ∀ d, IsProbabilityMeasure (T d)),
    ⨆ (μ : Measure (Types G)) (_ : IsProbabilityMeasure μ ∧ LostPrinciple.atMost h μ),
      ∑ d : ∀ i, Quotient (reportSetoid G (l i)),
        ENNReal.ofReal (∏ i, ∫ t, chance G (d i).out t ∂μ) * wasserstein G (T d) μ

/-- The least risk over all lists of positive sizes with sum at most T. -/
def riskAny (G : Subgroup (Equiv.Perm ι)) (h T : ℕ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (l : Fin k → ℕ) (_ : (∀ i, 1 ≤ l i) ∧ ∑ i, l i ≤ T), riskList G h l

theorem any_le_equal (h T : ℕ) : riskAny G h T ≤ riskEqual G h T := by
  refine le_iInf fun n => le_iInf fun N => le_iInf fun ⟨hn, _, hnN⟩ => ?_
  exact iInf_le_of_le N (iInf_le_of_le (fun _ => n) (iInf_le _ ⟨fun _ => hn, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]; exact hnN⟩))

theorem prod_ge {k : ℕ} (A : Fin k → ℝ) (h0 : ∀ i, 0 ≤ A i) (h1 : ∀ i, A i ≤ 1) (s : Finset (Fin k)) :
    1 - ∑ i ∈ s, (1 - A i) ≤ ∏ i ∈ s, A i ∧ ∏ i ∈ s, A i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have p0 : 0 ≤ ∏ i ∈ s, A i := Finset.prod_nonneg fun i _ => h0 i
    have := h0 a
    have := h1 a
    constructor
    · nlinarith [ih.1, ih.2]
    · nlinarith [ih.2]

/-- The common part of two product laws. -/
theorem common_list {k : ℕ} {R : Fin k → Type*} [∀ i, Fintype (R i)] {p q : ∀ i, R i → ℝ}
    (p0 : ∀ i r, 0 ≤ p i r) (q0 : ∀ i r, 0 ≤ q i r) (p1 : ∀ i, ∑ r, p i r = 1) (q1 : ∀ i, ∑ r, q i r = 1)
    (h : ∑ i, (1 - ∑ r, √(p i r * q i r)) ≤ 1/4) :
    1/4 ≤ ∑ d : ∀ i, R i, min (∏ i, p i (d i)) (∏ i, q i (d i)) := by
  have P0 (d : ∀ i, R i) : 0 ≤ ∏ j, p j (d j) := Finset.prod_nonneg fun _ _ => p0 _ _
  have Q0 (d : ∀ i, R i) : 0 ≤ ∏ j, q j (d j) := Finset.prod_nonneg fun _ _ => q0 _ _
  have words (f : ∀ i, R i → ℝ) : ∑ d : ∀ i, R i, ∏ i, f i (d i) = ∏ i, ∑ r, f i r := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun d : ∀ i, R i => ∏ j, √(p j (d j) * q j (d j)))
    (f := fun d => min (∏ j, p j (d j)) (∏ j, q j (d j)))
    (g := fun d => (∏ j, p j (d j)) + ∏ j, q j (d j)) (fun d _ => le_min (P0 d) (Q0 d))
    (fun d _ => add_nonneg (P0 d) (Q0 d)) fun d _ => by
      rw [← Finset.prod_pow, Finset.prod_congr rfl fun j _ => Real.sq_sqrt (mul_nonneg (p0 _ _) (q0 _ _)),
        Finset.prod_mul_distrib]
      rcases le_total (∏ j, p j (d j)) (∏ j, q j (d j)) with k | k
      · rw [min_eq_left k]
        exact mul_le_mul_of_nonneg_left (by linarith [P0 d]) (P0 d)
      · rw [min_eq_right k, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [Q0 d]) (Q0 d)
  rw [Finset.sum_add_distrib, words, words, words fun j r => √(p j r * q j r)] at cs
  simp only [p1, q1, Finset.prod_const_one] at cs
  have A1 (i) : ∑ r, √(p i r * q i r) ≤ 1 := by
    calc _ ≤ ∑ r, (p i r + q i r)/2 := Finset.sum_le_sum fun r _ => by
          refine Real.sqrt_le_iff.mpr ⟨by linarith [p0 i r, q0 i r], ?_⟩
          nlinarith [sq_nonneg (p i r - q i r)]
      _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, p1, q1]; norm_num
  have g := (prod_ge (fun i => ∑ r, √(p i r * q i r)) (fun i => Finset.sum_nonneg fun _ _ =>
    Real.sqrt_nonneg _) A1 univ).1
  have g' : 3/4 ≤ ∏ i, ∑ r, √(p i r * q i r) := by linarith
  have := pow_le_pow_left₀ (by norm_num) g' 2
  linarith

/-- Two mixtures on which a Lipschitz function has different means. -/
theorem two_points_list {h k : ℕ} {l : Fin k → ℕ} {μ ν : Measure (Types G)} (pμ : IsProbabilityMeasure μ)
    (pν : IsProbabilityMeasure ν) (aμ : LostPrinciple.atMost h μ) (aν : LostPrinciple.atMost h ν)
    (φ : C(Types G, ℝ)) (hφ : ∀ s t, φ s - φ t ≤ typeDist G s t)
    (aff : ∑ i, (1 - affinity G (l i) μ ν) ≤ 1/4) :
    ENNReal.ofReal (|∫ t, φ t ∂μ - ∫ t, φ t ∂ν| / 8) ≤ riskList G h l := by
  refine le_iInf₂ fun T hT => ?_
  set w := |∫ t, φ t ∂μ - ∫ t, φ t ∂ν| with hw
  set E : Measure (Types G) → ℝ≥0∞ := fun μ => ∑ d : ∀ i, Quotient (reportSetoid G (l i)),
    ENNReal.ofReal (∏ j, ∫ t, chance G (d j).out t ∂μ) * wasserstein G (T d) μ with hE
  have two : ENNReal.ofReal (w/4) ≤ E μ + E ν := by
    have c := common_list (fun i (r : Quotient (reportSetoid G (l i))) => report_nonneg μ r.out)
      (fun i r => report_nonneg ν r.out) (fun i => report_total (l i) μ) (fun i => report_total (l i) ν) aff
    have w0 : 0 ≤ w := abs_nonneg _
    calc ENNReal.ofReal (w/4) ≤ ENNReal.ofReal (∑ d : ∀ i, Quotient (reportSetoid G (l i)),
          min (∏ j, ∫ t, chance G (d j).out t ∂μ) (∏ j, ∫ t, chance G (d j).out t ∂ν) * w) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.sum_mul]
          have := mul_le_mul_of_nonneg_right c w0
          linarith
      _ = ∑ d : ∀ i, Quotient (reportSetoid G (l i)),
          ENNReal.ofReal (min (∏ j, ∫ t, chance G (d j).out t ∂μ)
            (∏ j, ∫ t, chance G (d j).out t ∂ν)) * ENNReal.ofReal w := by
          have m0 (d : ∀ i, Quotient (reportSetoid G (l i))) :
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

/-- One type: the error is at least of order T^(-1/2) for every list of sizes. -/
theorem list_one (b h : ℕ) (hb : 0 < b) (hh : 1 ≤ h) : ∃ a : ℝ, 0 < a ∧
    ∀ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin m), LostLabels.largest c = b → ∀ (T : ℕ), 1 ≤ T →
      ENNReal.ofReal (a * (T:ℝ)^(-(1/2:ℝ))) ≤ riskAny (LostLabels.renamings c) h T := by
  obtain ⟨δ, δ0, hδ⟩ := gap_exists hb 2
  obtain ⟨w, hw, w1, w2, cancel⟩ := weights (le_refl 1) (.inl rfl)
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add] at w1 w2
  set c₀ := min (w 1) (1/2) with hc₀
  have c0 : 0 < c₀ := lt_min (hw 1 (by omega)) (by norm_num)
  have c1 : c₀ ≤ 1/2 := min_le_right _ _
  set s := 3*c₀/32 with hs
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1/2 := by linarith
  refine ⟨s*δ/8, by positivity, fun m hm c hc T hT =>
    le_iInf fun k => le_iInf fun l => le_iInf fun ⟨hl, lT⟩ => ?_⟩
  subst hc
  obtain ⟨F⟩ := frame_exists c (by simpa using hm)
  have sing := singletons (block_separates (c := c) hb)
  have T0 : (0:ℝ) < T := by exact_mod_cast hT
  set r := (T:ℝ)^(-(1/2:ℝ)) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos T0 _
  have r1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hT) (by norm_num)
  have r2 : T * r^2 = 1 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul T0.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ T0.ne']
  let ρ : Set.Icc (0:ℝ) 1 := ⟨s*r, by positivity, by nlinarith⟩
  have ρe : (ρ:ℝ) = s*r := rfl
  have ρs : (ρ:ℝ) ≤ 1/2 := by rw [ρe]; nlinarith
  have q (n : ℕ) (hn : (n:ℝ) ≤ T) : (n:ℝ) * (ρ:ℝ)^2 ≤ s^2 := by
    calc (n:ℝ)*(ρ:ℝ)^2 ≤ T*(ρ:ℝ)^2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      _ = s^2 := by rw [ρe]; linear_combination s^2*r2
  have ss : s^2 ≤ 1/4 := by nlinarith
  have li (i) : (l i : ℝ) ≤ T := by
    exact_mod_cast (Finset.single_le_sum (fun i _ => Nat.zero_le (l i)) (Finset.mem_univ i)).trans lT
  have near (i) : 1 - affinity _ (l i) (F.even w ρ 1) (F.odd w ρ 1) ≤ 8/3/c₀ * ((l i)*(ρ:ℝ)^2) := by
    have small := (q (l i) (li i)).trans ss
    have a := Frame.near F one_pos hw (by simpa using w1) (by simpa using w2) cancel hb ρs small
    have e : LostLabels.largest c * (1+1-1) = LostLabels.largest c := by omega
    rw [← hc₀, e] at a
    have b1 : ((l i:ℝ)*(ρ:ℝ)^2)^LostLabels.largest c ≤ (l i)*(ρ:ℝ)^2 :=
      pow_le_of_le_one (by positivity) (small.trans (by norm_num)) hb.ne'
    have := mul_le_mul_of_nonneg_left b1 (by positivity : 0 ≤ 8/3/c₀)
    linarith
  have p1 : IsProbabilityMeasure (F.even w ρ 1) := mix_probability _ (fun i => hw _ (by omega)) (by
    simpa using w1)
  have p2 : IsProbabilityMeasure (F.odd w ρ 1) := mix_probability _ (fun i => hw _ (by omega)) (by
    simpa using w2)
  let φ : C(Types (LostLabels.renamings c), ℝ) := ⟨fun s => typeDist _ s (F.type ρ 0), dist_continuous _⟩
  have φe (s) : φ s = typeDist _ s (F.type ρ 0) := rfl
  have R := two_points_list (h := h) (l := l) p1 p2 (mix_atMost hh _ _) (mix_atMost hh _ _) φ
    (fun s s' => by have := typeDist_triangle s s' (F.type ρ 0); rw [φe, φe]; linarith) (by
      refine (Finset.sum_le_sum fun i _ => near i).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum]
      have h1 := mul_le_mul_of_nonneg_left (q _ (by exact_mod_cast lT)) (by positivity : 0 ≤ 8/3/c₀)
      have h2 : 8/3/c₀ * s^2 = s/4 := by rw [hs]; field_simp; norm_num
      linarith)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) R
  rw [Frame.even, Frame.odd, mix_integral _ fun i => hw _ (by omega), mix_integral _ fun i => hw _ (by omega)]
  simp only [Fin.sum_univ_one, Fin.val_zero, Fin.isValue, mul_zero, zero_add, φe, typeDist_self, w2, one_mul,
    zero_sub, abs_neg]
  rw [abs_of_nonneg (typeDist_nonneg _ _)]
  have := F.apart hδ ρ (j := 1) (k := 0) (by norm_num) (by norm_num) (by norm_num)
  rw [ρe] at this
  linarith

end LostBudget
