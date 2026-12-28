module

public import Review.BlocksThreeProof.Codes
public import Review.BlocksThreeProof.Linear
public import Mathlib.Tactic.NormNum

set_option linter.unusedSectionVars false
@[expose] public section

/-! # The exact factors for three slots and two trials -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace ChangingBlocks

/-- Finitely many types with weights form a law. -/
theorem exists_law {ι : Type*} [Fintype ι] {K : ℕ} (c : Fin K → ℝ) (q : Fin K → ι → ℝ)
    (hc : ∀ k, 0 ≤ c k) (sum : ∑ k, c k = 1) (hq : ∀ k, q k ∈ simplex ι) :
    ∃ μ : Measure (ι → ℝ), isLaw μ ∧ ∀ F : (ι → ℝ) → ℝ, ∫ p, F p ∂μ = ∑ k, c k * F (q k) := by
  refine ⟨∑ k, ENNReal.ofReal (c k) • Measure.dirac (q k), ⟨⟨?_⟩, ?_⟩, fun F => ?_⟩
  · simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hc k, sum, ENNReal.ofReal_one]
  · refine ae_finsetSum_measure_iff.mpr fun k _ => ?_
    refine Measure.ae_smul_measure ?_ _
    exact (ae_dirac_iff (p := (· ∈ simplex ι))
      LostLabels.simplex_compact.isClosed.measurableSet).mpr (hq k)
  · rw [integral_finsetSum_measure fun k _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc k), smul_eq_mul]

variable {μ ν : Measure (Fin 3 → ℝ)}

theorem two_eq (a b : Fin 3) : two μ ν a b = gap μ ν fun p => p a * p b := by
  unfold two
  rw [← seq_moment]
  congr 1
  funext p
  rw [Fin.prod_univ_two]; rfl

theorem block_compl (i : Fin 3) : ({i}ᶜ : Finset (Fin 3)).card = 2 := by
  rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

theorem compl_block {B : Finset (Fin 3)} (h : B.card = 2) : ∃ i, B = {i}ᶜ := by
  have : Bᶜ.card = 1 := by rw [Finset.card_compl, h, Fintype.card_fin]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp this
  exact ⟨i, by rw [← hi, compl_compl]⟩

theorem worst_le_of {R : Kind (Fin 3)} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i, distance R {i}ᶜ 2 μ ν ≤ D) : worst R 2 2 μ ν ≤ D := by
  refine Real.iSup_le (fun B => ?_) hD
  obtain ⟨i, hi⟩ := compl_block B.2
  rw [hi]; exact h i

theorem two_total (hμ : isLaw μ) (hν : isLaw ν) :
    2 * labelled 2 μ ν = |two μ ν 0 0| + |two μ ν 1 1| + |two μ ν 2 2| +
      |2 * two μ ν 1 2| + |2 * two μ ν 0 2| + |2 * two μ ν 0 1| := by
  rw [full_value hμ hν]
  simp only [Fin.sum_univ_three, two_symm (μ := μ) (ν := ν) 1 0, two_symm (μ := μ) (ν := ν) 2 0,
    two_symm (μ := μ) (ν := ν) 2 1, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  ring

theorem two_sum (hμ : isLaw μ) (hν : isLaw ν) :
    two μ ν 0 0 + two μ ν 1 1 + two μ ν 2 2 + 2 * two μ ν 1 2 + 2 * two μ ν 0 2 +
      2 * two μ ν 0 1 = 0 := by
  have := two_zero hμ hν
  simp only [Fin.sum_univ_three, two_symm (μ := μ) (ν := ν) 1 0, two_symm (μ := μ) (ν := ν) 2 0,
    two_symm (μ := μ) (ν := ν) 2 1] at this
  linarith

theorem lost_entries (hμ : isLaw μ) (hν : isLaw ν) (i j k : Fin 3)
    (h : (i, j, k) ∈ ({(0, 1, 2), (1, 0, 2), (2, 0, 1)} : Finset (Fin 3 × Fin 3 × Fin 3))) :
    2 * distance lost {i}ᶜ 2 μ ν = |two μ ν i i| + |2 * two μ ν i j + 2 * two μ ν i k| +
      |two μ ν j j + two μ ν k k| + |two μ ν j k + two μ ν j k| := by
  rw [lost_value hμ hν, lost_out i (two μ ν) two_symm j k h]

theorem pool_entries (hμ : isLaw μ) (hν : isLaw ν) (i j k : Fin 3)
    (h : (i, j, k) ∈ ({(0, 1, 2), (1, 0, 2), (2, 0, 1)} : Finset (Fin 3 × Fin 3 × Fin 3))) :
    2 * distance pooled {i}ᶜ 2 μ ν = |two μ ν i i| + |2 * two μ ν i j + 2 * two μ ν i k| +
      |two μ ν j j + two μ ν k k + 2 * two μ ν j k| := by
  rw [pool_value hμ hν, pool_out i (two μ ν) two_symm j k h]

theorem abs_eq' {a b : ℝ} (h : a = b ∨ a = -b) : |a| = |b| := abs_eq_abs.mpr h

theorem lost_upper (hμ : isLaw μ) (hν : isLaw ν) :
    labelled 2 μ ν ≤ 5/3 * worst lost 2 2 μ ν := by
  have d := fun i => distance_le_worst (μ := μ) (ν := ν) lost (block_compl i) 2
  have z := two_sum hμ hν
  have e0 := lost_entries hμ hν 0 1 2 (by simp)
  have e1 := lost_entries hμ hν 1 0 2 (by simp)
  have e2 := lost_entries hμ hν 2 0 1 (by simp)
  have t := two_total hμ hν
  have s1 := two_symm (μ := μ) (ν := ν) 1 0
  have s2 := two_symm (μ := μ) (ν := ν) 2 0
  have s3 := two_symm (μ := μ) (ν := ν) 2 1
  rw [s1] at e1
  rw [s2, s3] at e2
  have d0 := d 0
  have d1 := d 1
  have d2 := d 2
  have := lost_program (x := -two μ ν 0 0) (y := -two μ ν 1 1) (z := -two μ ν 2 2)
    (u := 2 * two μ ν 1 2) (v := 2 * two μ ν 0 2) (w := 2 * two μ ν 0 1)
    (s := -two μ ν 0 0 - two μ ν 1 1 - two μ ν 2 2) (D := worst lost 2 2 μ ν)
    (by ring) (by linarith) ?_ ?_ ?_
  · simp only [abs_neg] at this
    linarith
  · rw [abs_neg, abs_eq' (a := -two μ ν 0 0 - _) (b := two μ ν 1 1 + two μ ν 2 2)
      (Or.inl (by ring)), abs_eq' (a := _ - 2 * two μ ν 1 2) (b := 2 * two μ ν 0 1 + 2 * two μ ν 0 2)
      (Or.inl (by linarith)), show 2 * two μ ν 1 2 = two μ ν 1 2 + two μ ν 1 2 by ring]
    linarith
  · rw [abs_neg, abs_eq' (a := -two μ ν 1 1 - _) (b := two μ ν 0 0 + two μ ν 2 2)
      (Or.inl (by ring)), abs_eq' (a := _ - 2 * two μ ν 0 2) (b := 2 * two μ ν 0 1 + 2 * two μ ν 1 2)
      (Or.inl (by linarith)), show 2 * two μ ν 0 2 = two μ ν 0 2 + two μ ν 0 2 by ring]
    linarith
  · rw [abs_neg, abs_eq' (a := -two μ ν 2 2 - _) (b := two μ ν 0 0 + two μ ν 1 1)
      (Or.inl (by ring)), abs_eq' (a := _ - 2 * two μ ν 0 1) (b := 2 * two μ ν 0 2 + 2 * two μ ν 1 2)
      (Or.inl (by linarith)), show 2 * two μ ν 0 1 = two μ ν 0 1 + two μ ν 0 1 by ring]
    linarith

theorem pool_upper (hμ : isLaw μ) (hν : isLaw ν) :
    labelled 2 μ ν ≤ 5/2 * worst pooled 2 2 μ ν := by
  have d := fun i => distance_le_worst (μ := μ) (ν := ν) pooled (block_compl i) 2
  have z := two_sum hμ hν
  have e0 := pool_entries hμ hν 0 1 2 (by simp)
  have e1 := pool_entries hμ hν 1 0 2 (by simp)
  have e2 := pool_entries hμ hν 2 0 1 (by simp)
  have t := two_total hμ hν
  have s1 := two_symm (μ := μ) (ν := ν) 1 0
  have s2 := two_symm (μ := μ) (ν := ν) 2 0
  have s3 := two_symm (μ := μ) (ν := ν) 2 1
  rw [s1] at e1
  rw [s2, s3] at e2
  have d0 := d 0
  have d1 := d 1
  have d2 := d 2
  have := pool_program (x := -two μ ν 0 0) (y := -two μ ν 1 1) (z := -two μ ν 2 2)
    (u := 2 * two μ ν 1 2) (v := 2 * two μ ν 0 2) (w := 2 * two μ ν 0 1)
    (s := -two μ ν 0 0 - two μ ν 1 1 - two μ ν 2 2) (D := worst pooled 2 2 μ ν)
    (by ring) (by linarith) ?_ ?_ ?_
  · simp only [abs_neg] at this
    linarith
  · rw [abs_neg, abs_eq' (a := _ - 2 * two μ ν 1 2) (b := 2 * two μ ν 0 1 + 2 * two μ ν 0 2)
      (Or.inl (by linarith)), abs_eq' (a := -two μ ν 0 0 + 2 * two μ ν 1 2 - _)
        (b := two μ ν 1 1 + two μ ν 2 2 + 2 * two μ ν 1 2) (Or.inl (by ring))]
    linarith
  · rw [abs_neg, abs_eq' (a := _ - 2 * two μ ν 0 2) (b := 2 * two μ ν 0 1 + 2 * two μ ν 1 2)
      (Or.inl (by linarith)), abs_eq' (a := -two μ ν 1 1 + 2 * two μ ν 0 2 - _)
        (b := two μ ν 0 0 + two μ ν 2 2 + 2 * two μ ν 0 2) (Or.inl (by ring))]
    linarith
  · rw [abs_neg, abs_eq' (a := _ - 2 * two μ ν 0 1) (b := 2 * two μ ν 0 2 + 2 * two μ ν 1 2)
      (Or.inl (by linarith)), abs_eq' (a := -two μ ν 2 2 + 2 * two μ ν 0 1 - _)
        (b := two μ ν 0 0 + two μ ν 1 1 + 2 * two μ ν 0 1) (Or.inl (by ring))]
    linarith

/-- The six numbers for two explicit laws. -/
theorem two_explicit {K L : ℕ} {c : Fin K → ℝ} {q : Fin K → Fin 3 → ℝ} {d : Fin L → ℝ}
    {r : Fin L → Fin 3 → ℝ} (hμ : ∀ F : (Fin 3 → ℝ) → ℝ, ∫ p, F p ∂μ = ∑ k, c k * F (q k))
    (hν : ∀ F : (Fin 3 → ℝ) → ℝ, ∫ p, F p ∂ν = ∑ k, d k * F (r k)) (a b : Fin 3) :
    two μ ν a b = ∑ k, c k * (q k a * q k b) - ∑ k, d k * (r k a * r k b) := by
  rw [two_eq]; unfold gap; rw [hμ, hν]

theorem lost_example : ∃ μ ν : Measure (Fin 3 → ℝ), isLaw μ ∧ isLaw ν ∧
    labelled 2 μ ν = 5/8 ∧ worst lost 2 2 μ ν ≤ 3/8 := by
  obtain ⟨μ, hμ, iμ⟩ := exists_law ![1/4, 1/4, 1/2]
    ![![1, 0, 0], ![0, 1/2, 1/2], ![1/2, 1/2, 0]]
    (by intro k; fin_cases k <;> norm_num) (by norm_num [Fin.sum_univ_three])
    (by intro k; refine ⟨fun i => ?_, ?_⟩
        · fin_cases k <;> fin_cases i <;> norm_num
        · fin_cases k <;> norm_num [Fin.sum_univ_three])
  obtain ⟨ν, hν, iν⟩ := exists_law ![1/2, 5/16, 3/16]
    ![![1/2, 0, 1/2], ![0, 1, 0], ![0, 0, 1]]
    (by intro k; fin_cases k <;> norm_num) (by norm_num [Fin.sum_univ_three])
    (by intro k; refine ⟨fun i => ?_, ?_⟩
        · fin_cases k <;> fin_cases i <;> norm_num
        · fin_cases k <;> norm_num [Fin.sum_univ_three])
  have v := two_explicit iμ iν
  have v00 : two μ ν 0 0 = 1/4 := by rw [v]; norm_num [Fin.sum_univ_three]
  have v11 : two μ ν 1 1 = -1/8 := by rw [v]; norm_num [Fin.sum_univ_three]
  have v22 : two μ ν 2 2 = -1/4 := by rw [v]; norm_num [Fin.sum_univ_three]
  have v01 : two μ ν 0 1 = 1/8 := by rw [v]; norm_num [Fin.sum_univ_three]
  have v02 : two μ ν 0 2 = -1/8 := by rw [v]; norm_num [Fin.sum_univ_three]
  have v12 : two μ ν 1 2 = 1/16 := by rw [v]; norm_num [Fin.sum_univ_three]
  have s1 := two_symm (μ := μ) (ν := ν) 1 0
  have s2 := two_symm (μ := μ) (ν := ν) 2 0
  have s3 := two_symm (μ := μ) (ν := ν) 2 1
  refine ⟨μ, ν, hμ, hν, ?_, worst_le_of (by norm_num) fun i => ?_⟩
  · have t := two_total hμ hν
    rw [v00, v11, v22, v01, v02, v12] at t
    norm_num [abs_of_pos, abs_of_neg] at t
    linarith
  · fin_cases i
    · have e := lost_entries hμ hν 0 1 2 (by simp)
      rw [v00, v11, v22, v01, v02, v12] at e
      norm_num [abs_of_pos, abs_of_neg] at e
      simp only [Fin.zero_eta]; linarith
    · have e := lost_entries hμ hν 1 0 2 (by simp)
      rw [s1, v00, v11, v22, v01, v02, v12] at e
      norm_num [abs_of_pos, abs_of_neg] at e
      simp only [Fin.mk_one]; linarith
    · have e := lost_entries hμ hν 2 0 1 (by simp)
      rw [s2, s3, v00, v11, v22, v01, v02, v12] at e
      norm_num [abs_of_pos, abs_of_neg] at e
      simp only [Fin.reduceFinMk]; linarith

theorem pool_example : ∃ μ ν : Measure (Fin 3 → ℝ), isLaw μ ∧ isLaw ν ∧
    labelled 2 μ ν = 5/9 ∧ worst pooled 2 2 μ ν ≤ 2/9 := by
  obtain ⟨μ, hμ, iμ⟩ := exists_law ![2/3, 1/3] ![![1/2, 1/2, 0], ![0, 0, 1]]
    (by intro k; fin_cases k <;> norm_num) (by norm_num [Fin.sum_univ_two])
    (by intro k; refine ⟨fun i => ?_, ?_⟩
        · fin_cases k <;> fin_cases i <;> norm_num
        · fin_cases k <;> norm_num [Fin.sum_univ_three])
  obtain ⟨ν, hν, iν⟩ := exists_law ![2/9, 2/9, 1/3, 2/9]
    ![![0, 1/2, 1/2], ![1/2, 0, 1/2], ![1, 0, 0], ![0, 1, 0]]
    (by intro k; fin_cases k <;> norm_num) (by norm_num [Fin.sum_univ_four])
    (by intro k; refine ⟨fun i => ?_, ?_⟩
        · fin_cases k <;> fin_cases i <;> norm_num
        · fin_cases k <;> norm_num [Fin.sum_univ_three])
  have v := two_explicit iμ iν
  have v00 : two μ ν 0 0 = -2/9 := by
    rw [v]; norm_num [Fin.sum_univ_two, Fin.sum_univ_four]
  have v11 : two μ ν 1 1 = -1/9 := by
    rw [v]; norm_num [Fin.sum_univ_two, Fin.sum_univ_four]
  have v22 : two μ ν 2 2 = 2/9 := by
    rw [v]; norm_num [Fin.sum_univ_two, Fin.sum_univ_four]
  have v01 : two μ ν 0 1 = 1/6 := by
    rw [v]; norm_num [Fin.sum_univ_two, Fin.sum_univ_four]
  have v02 : two μ ν 0 2 = -1/18 := by
    rw [v]; norm_num [Fin.sum_univ_two, Fin.sum_univ_four]
  have v12 : two μ ν 1 2 = -1/18 := by
    rw [v]; norm_num [Fin.sum_univ_two, Fin.sum_univ_four]
  have s1 := two_symm (μ := μ) (ν := ν) 1 0
  have s2 := two_symm (μ := μ) (ν := ν) 2 0
  have s3 := two_symm (μ := μ) (ν := ν) 2 1
  refine ⟨μ, ν, hμ, hν, ?_, worst_le_of (by norm_num) fun i => ?_⟩
  · have t := two_total hμ hν
    rw [v00, v11, v22, v01, v02, v12] at t
    norm_num [abs_of_pos, abs_of_neg] at t
    linarith
  · fin_cases i
    · have e := pool_entries hμ hν 0 1 2 (by simp)
      rw [v00, v11, v22, v01, v02, v12] at e
      norm_num [abs_of_pos, abs_of_neg] at e
      simp only [Fin.zero_eta]; linarith
    · have e := pool_entries hμ hν 1 0 2 (by simp)
      rw [s1, v00, v11, v22, v01, v02, v12] at e
      norm_num [abs_of_pos, abs_of_neg] at e
      simp only [Fin.mk_one]; linarith
    · have e := pool_entries hμ hν 2 0 1 (by simp)
      rw [s2, s3, v00, v11, v22, v01, v02, v12] at e
      norm_num [abs_of_pos, abs_of_neg] at e
      simp only [Fin.reduceFinMk]; linarith

theorem sharp_lost (C : ℝ) :
    (∀ μ ν : Measure (Fin 3 → ℝ), isLaw μ → isLaw ν →
      labelled 2 μ ν ≤ C * worst lost 2 2 μ ν) ↔ 5/3 ≤ C := by
  constructor
  · intro h
    obtain ⟨μ, ν, hμ, hν, l, w⟩ := lost_example
    have h := h μ ν hμ hν
    have w0 := worst_nonneg (μ := μ) (ν := ν) lost 2 2
    rw [l] at h
    have wp : 0 < worst lost 2 2 μ ν := by
      refine lt_of_le_of_ne w0 fun e => ?_
      rw [← e, mul_zero] at h
      norm_num at h
    by_contra lt
    have := mul_lt_mul_of_pos_right (not_le.mp lt) wp
    linarith
  · intro hC μ ν hμ hν
    exact (lost_upper hμ hν).trans (mul_le_mul_of_nonneg_right hC (worst_nonneg _ _ _))

theorem sharp_pooled (C : ℝ) :
    (∀ μ ν : Measure (Fin 3 → ℝ), isLaw μ → isLaw ν →
      labelled 2 μ ν ≤ C * worst pooled 2 2 μ ν) ↔ 5/2 ≤ C := by
  constructor
  · intro h
    obtain ⟨μ, ν, hμ, hν, l, w⟩ := pool_example
    have h := h μ ν hμ hν
    have w0 := worst_nonneg (μ := μ) (ν := ν) pooled 2 2
    rw [l] at h
    have wp : 0 < worst pooled 2 2 μ ν := by
      refine lt_of_le_of_ne w0 fun e => ?_
      rw [← e, mul_zero] at h
      norm_num at h
    by_contra lt
    have := mul_lt_mul_of_pos_right (not_le.mp lt) wp
    linarith
  · intro hC μ ν hμ hν
    exact (pool_upper hμ hν).trans (mul_le_mul_of_nonneg_right hC (worst_nonneg _ _ _))

end ChangingBlocks
