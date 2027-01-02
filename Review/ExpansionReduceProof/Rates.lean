module

public import Review.ExpansionReduceProof.Defs
public import Review.ExpansionTermsProof.ReductionBridge

@[expose] public section

/-! # Exponential rates -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology ExpansionTermsReduction
open scoped Classical ENNReal

variable {f g : ℕ → ℝ} {A B : ℝ}

/-- The base of `f` is at most `B`, for `f ≥ 0`. -/
def Rate (B : ℝ) (f : ℕ → ℝ) : Prop := ∀ c, B < c → ∀ᶠ n : ℕ in atTop, f n ≤ c ^ n

theorem Rate.base (hB : 0 ≤ B) (hf : ∀ n, 0 ≤ f n) (h : Rate B f) :
    base f ≤ ENNReal.ofReal B := by
  refine base_le hB fun c hc => ?_
  filter_upwards [h c hc] with n hn
  rwa [abs_of_nonneg (hf n)]

theorem Rate.mono (h : Rate B g) (hfg : ∀ᶠ n : ℕ in atTop, f n ≤ g n) : Rate B f := by
  intro c hc
  filter_upwards [h c hc, hfg] with n h1 h2
  exact h2.trans h1

theorem Rate.le (h : Rate A f) (hAB : A ≤ B) : Rate B f := fun c hc => h c (hAB.trans_lt hc)

/-- A polynomial factor is absorbed by a larger base. -/
theorem poly_absorb {b c : ℝ} (hb : 0 ≤ b) (hbc : b < c) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) + 1) ^ k * b ^ n ≤ c ^ n := by
  have hc : 0 < c := hb.trans_lt hbc
  have h1 : |b / c| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_lt_one hc).mpr hbc
  have h3 : Tendsto (fun n : ℕ => (|C| * 2 ^ k) * ((n : ℝ) ^ k * (b / c) ^ n)) atTop (𝓝 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k h1).const_mul (|C| * 2 ^ k)
    rwa [mul_zero] at this
  filter_upwards [h3.eventually (ge_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hn hn1
  have h4 : ((n : ℝ) + 1) ^ k ≤ 2 ^ k * (n : ℝ) ^ k := by
    rw [← mul_pow]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  calc C * ((n : ℝ) + 1) ^ k * b ^ n ≤ |C| * (2 ^ k * (n : ℝ) ^ k) * b ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (le_abs_self C) h4 (by positivity) (abs_nonneg C)
    _ = (|C| * 2 ^ k) * ((n : ℝ) ^ k * (b / c) ^ n) * c ^ n := by
        rw [div_pow]
        field_simp
    _ ≤ 1 * c ^ n := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = c ^ n := one_mul _

theorem Rate.poly (hB : 0 ≤ B) (hf : ∀ n, 0 ≤ f n) (h : Rate B f) (C : ℝ) (k : ℕ) :
    Rate B fun n => C * ((n : ℝ) + 1) ^ k * f n := by
  intro c hc
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  filter_upwards [h b hb1, poly_absorb (hB.trans hb1.le) hb2 |C| k] with n h1 h2
  refine le_trans ?_ h2
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    (hf n)).trans ?_
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem Rate.add (hB : 0 ≤ B) (hf : Rate B f) (hg : Rate B g) :
    Rate B fun n => f n + g n := by
  intro c hc
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  filter_upwards [hf b hb1, hg b hb1, poly_absorb (hB.trans hb1.le) hb2 2 0] with n h1 h2 h3
  rw [pow_zero, mul_one] at h3
  linarith

theorem Rate.mul (hA : 0 ≤ A) (hB : 0 ≤ B) (hg0 : ∀ n, 0 ≤ g n)
    (hf : Rate A f) (hg : Rate B g) : Rate (A * B) fun n => f n * g n := by
  intro c hc
  obtain ⟨a, ha, ha'⟩ : ∃ a, A < a ∧ a * B < c := by
    have h1 : ContinuousAt (fun a : ℝ => a * B) A := by fun_prop
    obtain ⟨w, hw, h⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (gt_mem_nhds hc))
    refine ⟨A + w / 2, by linarith, h ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have ha0 : 0 < a := hA.trans_lt ha
  obtain ⟨b, hb, hb'⟩ : ∃ b, B < b ∧ a * b < c :=
    ⟨(B + c / a) / 2, by
      have : B < c / a := by rwa [lt_div_iff₀ ha0, mul_comm]
      linarith, by
      have h1 : B < c / a := by rwa [lt_div_iff₀ ha0, mul_comm]
      have h2 : (B + c / a) / 2 < c / a := by linarith
      calc a * ((B + c / a) / 2) < a * (c / a) := mul_lt_mul_of_pos_left h2 ha0
        _ = c := by field_simp⟩
  filter_upwards [hf a ha, hg b hb] with n h1 h2
  have hb0 : 0 < b := hB.trans_lt hb
  calc f n * g n ≤ a ^ n * b ^ n := mul_le_mul h1 h2 (hg0 n) (by positivity)
    _ = (a * b) ^ n := (mul_pow _ _ _).symm
    _ ≤ c ^ n := pow_le_pow_left₀ (by positivity) hb'.le n

/-- A sum over at most `s` labels has polynomially many terms. -/
theorem card_small (n s : ℕ) : (univ.filter fun S : Finset (Fin n) => S.card ≤ s).card ≤ (n + 1) ^ s := by
  have h1 : (univ.filter fun S : Finset (Fin n) => S.card ≤ s) ⊆
      (univ : Finset (Fin s → Option (Fin n))).image
        fun f => univ.filter fun i => ∃ a, f a = some i := by
    intro S hS
    have hS' := (mem_filter.mp hS).2
    refine mem_image.mpr ⟨fun a => if h : a.val < S.card then some (S.orderEmbOfFin rfl ⟨a, h⟩) else none,
      mem_univ _, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a, ha⟩
      split at ha
      · rw [← Option.some.inj ha]
        exact S.orderEmbOfFin_mem rfl _
      · exact absurd ha (by simp)
    · intro hi
      have h2 : i ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [S.range_orderEmbOfFin rfl]
        exact hi
      obtain ⟨a, ha⟩ := h2
      refine ⟨⟨a, a.2.trans_le hS'⟩, ?_⟩
      simp only [a.2, dite_true]
      rw [← ha]
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  simp

end FiniteMath.Verification.ExpansionReduceSteps
end
