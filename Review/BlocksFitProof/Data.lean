module

public import Review.BlocksRatesProof.Main
public import Review.LostSampleProof.Tail

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Several groups for every block, and how far frequencies are from probabilities -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Fit

variable {ι : Type*} [Fintype ι]

abbrev Data (ι : Type*) (b n N : ℕ) := {B : Finset ι // B.card = b} → Fin N → Fin n → ι

/-- Probability of one result of the trials of a group. -/
def one (μ : Measure (ι → ℝ)) {n : ℕ} (x : Fin n → ι) : ℝ := ∫ p, ∏ t, p (x t) ∂μ

def dataChance (μ : Measure (ι → ℝ)) {b n N : ℕ} (d : Data ι b n N) : ℝ :=
  ∏ B, ∏ j, ∫ p, ∏ t, p (d B j t) ∂μ

def estimator (R : Kind ι) {b n N : ℕ} (T : Data ι b n N → Measure (ι → ℝ)) : Prop :=
  (∀ d, isLaw (T d)) ∧ ∀ d e, (∀ B j, R B.1 n (d B j) (e B j)) → T d = T e

def error {b n N : ℕ} (T : Data ι b n N → Measure (ι → ℝ)) (μ : Measure (ι → ℝ)) : ℝ≥0∞ :=
  ∑ d, ENNReal.ofReal (dataChance μ d) * Rates.wasserstein (T d) μ

variable {μ ν : Measure (ι → ℝ)}

theorem one_eq {n : ℕ} (x : Fin n → ι) : one μ x = ∫ p, mon (count x) p ∂μ := by
  simp only [one, prod_count]

theorem one_nonneg (hμ : isLaw μ) {n : ℕ} (x : Fin n → ι) : 0 ≤ one μ x :=
  integral_nonneg_of_ae (hμ.2.mono fun _ hp => Finset.prod_nonneg fun _ _ => hp.1 _)

theorem event_eq (hμ : isLaw μ) {n : ℕ} (E : Finset (Fin n → ι)) :
    eventChance μ E = ∑ x ∈ E, one μ x := by
  unfold eventChance one
  refine integral_finsetSum _ fun x _ => ?_
  simp only [prod_count]
  exact hμ.integrable (mon_continuous _)

theorem one_total (hμ : isLaw μ) (n : ℕ) : ∑ x : Fin n → ι, one μ x = 1 := by
  rw [← event_eq hμ univ]
  have := hμ.1
  have e : ∀ᵐ p ∂μ, ∑ x : Fin n → ι, ∏ j, p (x j) = 1 := hμ.2.mono fun p hp => by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum fun _ : Fin n => univ]
    simp [hp.2]
  rw [eventChance, integral_congr_ae e]
  simp

theorem dataChance_eq {b n N : ℕ} (d : Data ι b n N) :
    dataChance μ d = ∏ B, LostSample.draws (one μ) (d B) := rfl

theorem dataChance_nonneg (hμ : isLaw μ) {b n N : ℕ} (d : Data ι b n N) : 0 ≤ dataChance μ d :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => one_nonneg hμ _

/-- The mean of a function of one of several independent draws. -/
theorem marginal {J Y : Type*} [Fintype J] [DecidableEq J] [Fintype Y] {P : Y → ℝ} (P1 : ∑ y, P y = 1) (i : J)
    (g : Y → ℝ) : ∑ d : J → Y, (∏ j, P (d j)) * g (d i) = ∑ y, P y * g y := by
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

theorem data_marginal (hμ : isLaw μ) {b n N : ℕ} (B : {B : Finset ι // B.card = b})
    (g : (Fin N → Fin n → ι) → ℝ) :
    ∑ d : Data ι b n N, dataChance μ d * g (d B) =
      ∑ y : Fin N → Fin n → ι, LostSample.draws (one μ) y * g y :=
  marginal (LostSample.draws_total (one_total hμ n) N) B g

theorem data_total (hμ : isLaw μ) (b n N : ℕ) : ∑ d : Data ι b n N, dataChance μ d = 1 := by
  have := LostSample.draws_total (one_total hμ n) N
  simp only [dataChance_eq]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum fun _ => univ]
  simp [this]

/-- Share of the groups with a result in E. -/
def share {n N : ℕ} (E : Finset (Fin n → ι)) (y : Fin N → Fin n → ι) : ℝ :=
  (∑ j, if y j ∈ E then (1:ℝ) else 0) / N

/-- Frequency minus probability. -/
def off (μ : Measure (ι → ℝ)) {n N : ℕ} (E : Finset (Fin n → ι)) (y : Fin N → Fin n → ι) : ℝ :=
  share E y - eventChance μ E

theorem mean_share (hμ : isLaw μ) {n N : ℕ} (hN : 1 ≤ N) (E : Finset (Fin n → ι)) :
    ∑ y : Fin N → Fin n → ι, LostSample.draws (one μ) y * share E y = eventChance μ E := by
  have N0 : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp only [share, mul_div_assoc', Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [LostSample.draws_one (one_total hμ n) _ fun x => if x ∈ E then (1:ℝ) else 0]
  rw [event_eq hμ]
  simp
  field_simp

theorem exp_off (hμ : isLaw μ) {n N : ℕ} (hN : 1 ≤ N) (E : Finset (Fin n → ι)) (s : ℝ) :
    ∑ y : Fin N → Fin n → ι, LostSample.draws (one μ) y * Real.exp (s * off μ E y) ≤
      Real.exp (N * (s^2 * (1/N)^2 / 8)) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have := LostSample.moment_generating (one_nonneg hμ (n := n)) (one_total hμ n) (r := 1/N) s
    (share E) fun i z x y => by
      rw [share, share, ← sub_div, ← Finset.sum_sub_distrib]
      refine div_le_div_of_nonneg_right ?_ N0.le
      rw [Finset.sum_eq_single i]
      · simp only [Function.update_self]
        split_ifs <;> norm_num
      · intro j _ hj
        simp [Function.update_of_ne hj]
      · simp
  rwa [mean_share hμ hN] at this

/-- Both exponentials of the scaled error. -/
def both (μ : Measure (ι → ℝ)) {n N : ℕ} (E : Finset (Fin n → ι)) (y : Fin N → Fin n → ι) : ℝ :=
  Real.exp (√N * off μ E y) + Real.exp (-√N * off μ E y)

theorem mean_both (hμ : isLaw μ) {n N : ℕ} (hN : 1 ≤ N) (E : Finset (Fin n → ι)) :
    ∑ y : Fin N → Fin n → ι, LostSample.draws (one μ) y * both μ E y ≤ 6 := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have h1 := exp_off hμ hN E (√N)
  have h2 := exp_off hμ hN E (-√N)
  have e : (N:ℝ) * (√N^2 * (1/N)^2 / 8) = 1/8 := by
    rw [Real.sq_sqrt N0.le]; field_simp
  rw [neg_sq] at h2
  rw [e] at h1 h2
  have : Real.exp (1/8) ≤ 3 := (Real.exp_le_exp.mpr (by norm_num : (1/8:ℝ) ≤ 1)).trans
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  simp only [both, mul_add, Finset.sum_add_distrib]
  linarith

theorem both_ge {n N : ℕ} (E : Finset (Fin n → ι)) (y : Fin N → Fin n → ι) :
    √N * |off μ E y| ≤ both μ E y ∧ Real.exp (√N * |off μ E y|) ≤ both μ E y := by
  have a := Real.exp_pos (√N * off μ E y)
  have b := Real.exp_pos (-√N * off μ E y)
  have k : Real.exp (√N * |off μ E y|) ≤ both μ E y := by
    unfold both
    rcases abs_cases (off μ E y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith
    · rw [mul_neg, ← neg_mul]; linarith
  exact ⟨by linarith [Real.add_one_le_exp (√N * |off μ E y|)], k⟩

/-- The sum over all blocks and events. -/
def noise (μ : Measure (ι → ℝ)) {b n N : ℕ} (d : Data ι b n N) : ℝ :=
  ∑ B, ∑ E : Finset (Fin n → ι), both μ E (d B)

theorem both_nonneg {n N : ℕ} (E : Finset (Fin n → ι)) (y : Fin N → Fin n → ι) : 0 ≤ both μ E y := by
  unfold both; positivity

theorem noise_nonneg {b n N : ℕ} (d : Data ι b n N) : 0 ≤ noise μ d :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => both_nonneg _ _

theorem both_le_noise {b n N : ℕ} (d : Data ι b n N) (B : {B : Finset ι // B.card = b})
    (E : Finset (Fin n → ι)) : both μ E (d B) ≤ noise μ d :=
  (Finset.single_le_sum (f := fun E => both μ E (d B)) (fun E _ => both_nonneg E _)
    (mem_univ E)).trans (Finset.single_le_sum
      (f := fun B => ∑ E : Finset (Fin n → ι), both μ E (d B))
      (fun B _ => Finset.sum_nonneg fun E _ => both_nonneg E _) (mem_univ B))

def terms (ι : Type*) [Fintype ι] (b n : ℕ) : ℝ :=
  Fintype.card {B : Finset ι // B.card = b} * (Fintype.card (Finset (Fin n → ι)) * 6)

theorem mean_noise (hμ : isLaw μ) {b n N : ℕ} (hN : 1 ≤ N) :
    ∑ d : Data ι b n N, dataChance μ d * noise μ d ≤ terms ι b n := by
  simp only [noise, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ B ∈ (univ : Finset {B : Finset ι // B.card = b}), ∑ d : Data ι b n N,
      ∑ E : Finset (Fin n → ι), dataChance μ d * both μ E (d B) ≤
        Fintype.card (Finset (Fin n → ι)) * 6 := by
    intro B hB; clear hB
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ 6 fun E _ => ?_).trans (by rw [nsmul_eq_mul]; rfl)
    rw [data_marginal hμ B (both μ E)]
    exact mean_both hμ hN E
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans (by rw [nsmul_eq_mul]; rfl)

/-- A pointwise bound of the error gives a bound of its mean. -/
theorem error_le (hμ : isLaw μ) {b n N : ℕ} (hN : 1 ≤ N) {T : Data ι b n N → Measure (ι → ℝ)}
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ d, Rates.wasserstein (T d) μ ≤ ENNReal.ofReal (A * (1 + noise μ d))) :
    error T μ ≤ ENNReal.ofReal (A * (1 + terms ι b n)) := by
  calc error T μ ≤ ∑ d, ENNReal.ofReal (dataChance μ d * (A * (1 + noise μ d))) :=
        Finset.sum_le_sum fun d _ => by
          rw [ENNReal.ofReal_mul (dataChance_nonneg hμ d)]
          exact mul_le_mul_right (h d) _
    _ = ENNReal.ofReal (∑ d, dataChance μ d * (A * (1 + noise μ d))) :=
        (ENNReal.ofReal_sum_of_nonneg fun d _ => mul_nonneg (dataChance_nonneg hμ d)
          (mul_nonneg hA (add_nonneg zero_le_one (noise_nonneg d)))).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : ∑ d : Data ι b n N, dataChance μ d * (A * (1 + noise μ d)) =
            A * (∑ d : Data ι b n N, dataChance μ d + ∑ d : Data ι b n N, dataChance μ d * noise μ d) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by ring
        rw [e, data_total hμ]
        exact mul_le_mul_of_nonneg_left (by linarith [mean_noise hμ hN (b := b) (n := n)]) hA

end Fit
end ChangingBlocks
