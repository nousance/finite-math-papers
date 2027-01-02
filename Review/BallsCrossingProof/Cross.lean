module

public import Review.BallsCrossingProof.Series
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # One crossing of the two exponents -/

namespace BallsCross
open Real Finset

noncomputable def F (u v : ℝ) : ℝ := (u + v) * log (u + v) - u * log u - v * log v

noncomputable def eqc (n d : ℝ) : ℝ := 4 * (n - d - √((n - d) * (n - 2 * d)) / √2) * log 2
noncomputable def unc (n d : ℝ) : ℝ := 2 * F d (n - d - √(d * (n - 2 * d)))

noncomputable def g (u : ℝ) : ℝ := log 2 / (√(2 + 2 * u ^ 2) + 1 + u) - u * C (u * (1 - u))

/-- The normalized difference of the two exponents. -/
noncomputable def Δ (u : ℝ) : ℝ :=
  F 1 (1 - u * (1 - u)) - (2 * (1 + u ^ 2) - u * √(2 + 2 * u ^ 2)) * log 2

lemma Δ_cont : Continuous Δ := by
  have h := continuous_mul_log
  unfold Δ F
  have h1 : Continuous fun u : ℝ => 1 - u * (1 - u) := by fun_prop
  have h2 : Continuous fun u : ℝ => 1 + (1 - u * (1 - u)) := by fun_prop
  have h3 : Continuous fun u : ℝ => (2 * (1 + u ^ 2) - u * √(2 + 2 * u ^ 2)) * log 2 := by fun_prop
  exact (((h.comp h2).sub continuous_const).sub (h.comp h1)).sub h3

lemma Δ_eq {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : Δ u = u * (1 - u) ^ 2 * g u := by
  have hw : 0 < u * (1 - u) := mul_pos h0 (by linarith)
  have hw1 : u * (1 - u) < 1 := by nlinarith
  have hS := S_eq hw.le hw1
  have hq : √(2 + 2 * u ^ 2) ^ 2 = 2 + 2 * u ^ 2 := sq_sqrt (by positivity)
  have hq0 : 0 ≤ √(2 + 2 * u ^ 2) := sqrt_nonneg _
  have e : log (1 + (1 - u * (1 - u))) = log 2 + log (1 - u * (1 - u) / 2) := by
    rw [← log_mul two_ne_zero (by linarith)]; congr 1; ring
  unfold Δ F g
  rw [e, log_one]
  have k : u * (1 - u) ^ 2 * (log 2 / (√(2 + 2 * u ^ 2) + 1 + u)) =
      u * (√(2 + 2 * u ^ 2) - (1 + u)) * log 2 := by
    have : √(2 + 2 * u ^ 2) + 1 + u ≠ 0 := by positivity
    rw [← mul_div_assoc, div_eq_iff this]
    linear_combination -(u * log 2) * hq
  rw [mul_sub (u * (1 - u) ^ 2), k]
  linear_combination -hS

lemma uC_mono {a b : ℝ} (h0 : 0 < a) (h : a < b) (h1 : b < 1) :
    a * C (a * (1 - a)) < b * C (b * (1 - b)) := by
  have wa : 0 ≤ a * (1 - a) := mul_nonneg h0.le (by linarith)
  have wb : 0 ≤ b * (1 - b) := mul_nonneg (by linarith) (by linarith)
  have qa : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  have qb : b * (1 - b) ≤ 1 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
  have ca := C_ge wa (by linarith)
  rcases le_total (a * (1 - a)) (b * (1 - b)) with hw | hw
  · have := C_mono wa hw (by linarith)
    nlinarith
  · have hl := C_lip wb hw qa
    have e : a * (1 - a) - b * (1 - b) = (b - a) * (a + b - 1) := by ring
    rw [e] at hl
    have hs : 0 ≤ a + b - 1 := by
      by_contra hc
      have : (b - a) * (a + b - 1) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    have k1 : b * (a + b - 1) ≤ 1 := by nlinarith
    have k2 : b * (C (a * (1 - a)) - C (b * (1 - b))) ≤ b * (2 / 9 * ((b - a) * (a + b - 1))) :=
      mul_le_mul_of_nonneg_left hl (by linarith)
    have k3 : (b - a) * (b * (a + b - 1)) ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left k1 (by linarith)
    have k4 : (b - a) * (1 / 4) ≤ (b - a) * C (a * (1 - a)) :=
      mul_le_mul_of_nonneg_left ca (by linarith)
    nlinarith

lemma g_anti {a b : ℝ} (h0 : 0 < a) (h : a < b) (h1 : b < 1) : g b < g a := by
  have h2 := uC_mono h0 h h1
  have h3 : √(2 + 2 * a ^ 2) ≤ √(2 + 2 * b ^ 2) := sqrt_le_sqrt (by nlinarith)
  have h4 : log 2 / (√(2 + 2 * b ^ 2) + 1 + b) ≤ log 2 / (√(2 + 2 * a ^ 2) + 1 + a) := by
    have := log_pos one_lt_two
    gcongr
  unfold g
  linarith

lemma g_lo : 0 < g 0.718736 := by
  have h1 : √(2 + 2 * (0.718736 : ℝ) ^ 2) ≤ 1.741597795 := by
    rw [sqrt_le_left (by norm_num)]; norm_num
  have h2 := C_upper (w := 0.718736 * (1 - 0.718736)) (by norm_num) (by norm_num) 10
  have h3 : (0.6931471803 : ℝ) / (1.741597795 + 1 + 0.718736) ≤
      log 2 / (√(2 + 2 * (0.718736 : ℝ) ^ 2) + 1 + 0.718736) := by
    have := log_two_gt_d9
    gcongr
  unfold g
  simp only [sum_range_succ, sum_range_zero, c] at h2
  norm_num at h2 h3 ⊢
  linarith

lemma g_hi : g 0.71874 < 0 := by
  have h1 : 1.741601093 ≤ √(2 + 2 * (0.71874 : ℝ) ^ 2) := by
    apply le_sqrt_of_sq_le; norm_num
  have h2 := C_lower (w := 0.71874 * (1 - 0.71874)) (by norm_num) (by norm_num) 10
  have h3 : log 2 / (√(2 + 2 * (0.71874 : ℝ) ^ 2) + 1 + 0.71874) ≤
      (0.6931471808 : ℝ) / (1.741601093 + 1 + 0.71874) := by
    have := log_two_lt_d9
    gcongr
  unfold g
  simp only [sum_range_succ, sum_range_zero, c] at h2
  norm_num at h2 h3 ⊢
  linarith

lemma root : ∃ u : ℝ, 0.718736 < u ∧ u < 0.71874 ∧ g u = 0 := by
  have a : 0 < Δ 0.718736 := by
    rw [Δ_eq (by norm_num) (by norm_num)]; exact mul_pos (by norm_num) g_lo
  have b : Δ 0.71874 < 0 := by
    rw [Δ_eq (by norm_num) (by norm_num)]; exact mul_neg_of_pos_of_neg (by norm_num) g_hi
  obtain ⟨u, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo' (by norm_num : (0.718736 : ℝ) ≤ 0.71874)
    Δ_cont.continuousOn ⟨b, a⟩
  refine ⟨u, h1, h2, ?_⟩
  rw [Δ_eq (by linarith) (by linarith)] at h3
  have : u * (1 - u) ^ 2 ≠ 0 :=
    mul_ne_zero (by linarith) (pow_ne_zero 2 (by linarith))
  exact (mul_eq_zero.mp h3).resolve_left this

/-- Homogeneity: the difference in terms of u = √(z / d). -/
lemma diff_eq {n d : ℝ} (h1 : n / 3 < d) (h2 : d < n / 2) :
    unc n d - eqc n d = 2 * d * Δ (√((n - 2 * d) / d)) := by
  have hd : 0 < d := by linarith
  have hz : 0 < n - 2 * d := by linarith
  set u := √((n - 2 * d) / d) with hu
  have u2 : u ^ 2 = (n - 2 * d) / d := sq_sqrt (by positivity)
  have u0 : 0 < u := sqrt_pos.mpr (by positivity)
  have u1 : u < 1 := by
    rw [hu, sqrt_lt' one_pos, one_pow, div_lt_one hd]; linarith
  have z : n - 2 * d = d * u ^ 2 := by rw [u2]; field_simp
  have q : n - d = d * (1 + u ^ 2) := by linarith
  have r1 : √(d * (n - 2 * d)) = d * u := by
    rw [z, show d * (d * u ^ 2) = (d * u) ^ 2 by ring]; exact sqrt_sq (by positivity)
  have r2 : √((n - d) * (n - 2 * d)) / √2 = d * (u * √(2 + 2 * u ^ 2)) / 2 := by
    rw [z, q, show d * (1 + u ^ 2) * (d * u ^ 2) = (d * u) ^ 2 * (1 + u ^ 2) by ring,
      sqrt_mul (by positivity), sqrt_sq (by positivity),
      show 2 + 2 * u ^ 2 = 2 * (1 + u ^ 2) by ring, sqrt_mul zero_le_two]
    have : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
    have : √2 ≠ (0 : ℝ) := by positivity
    field_simp
    linarith
  have hw : 0 < 1 - u * (1 - u) := by nlinarith
  have hF : F d (d * (1 - u * (1 - u))) = d * F 1 (1 - u * (1 - u)) := by
    unfold F
    rw [show d + d * (1 - u * (1 - u)) = d * (1 + (1 - u * (1 - u))) by ring,
      log_mul hd.ne' (by linarith), log_mul hd.ne' hw.ne', log_one]
    ring
  unfold unc eqc Δ
  rw [r2, r1, q, show d * (1 + u ^ 2) - d * u = d * (1 - u * (1 - u)) by ring, hF]
  ring

/-- p separates the two expressions at every admissible pair of integers. -/
def Splits (p : ℝ) : Prop := ∀ n d : ℕ, (n : ℝ) / 3 < d → (d : ℝ) < n / 2 →
  ((d : ℝ) / n < p → unc n d < eqc n d) ∧ (p < (d : ℝ) / n → eqc n d < unc n d)

theorem crossing : ∃ p : ℝ, 1 / 3 < p ∧ p < 1 / 2 ∧ |p - 0.397364| < 5e-7 ∧
    (∀ n d : ℝ, n / 3 < d → d < n / 2 →
      (d / n < p → unc n d < eqc n d) ∧ (p < d / n → eqc n d < unc n d)) := by
  obtain ⟨v, v1, v2, hv⟩ := root
  have lo : (0.3973635 : ℝ) < 1 / (2 + v ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hi : 1 / (2 + v ^ 2) < (0.3973645 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨1 / (2 + v ^ 2), by linarith, by linarith, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num <;> norm_num at lo hi <;> linarith
  intro n d h1 h2
  have hd : 0 < d := by linarith
  have hn : 0 < n := by linarith
  have key := diff_eq h1 h2
  set u := √((n - 2 * d) / d) with hu
  have u2 : u ^ 2 = (n - 2 * d) / d := sq_sqrt (div_nonneg (by linarith) hd.le)
  have u0 : 0 < u := sqrt_pos.mpr (div_pos (by linarith) hd)
  have u1 : u < 1 := by
    rw [hu, sqrt_lt' one_pos, one_pow, div_lt_one hd]; linarith
  have r : d / n = 1 / (2 + u ^ 2) := by rw [u2]; field_simp; rw [add_sub_cancel, div_self hn.ne']
  rw [Δ_eq u0 u1] at key
  have pos : 0 < 2 * d * (u * (1 - u) ^ 2) :=
    mul_pos (by linarith) (mul_pos u0 (pow_pos (by linarith) 2))
  rw [r]
  constructor
  · intro h
    rw [one_div_lt_one_div (by positivity) (by positivity)] at h
    have : v < u := lt_of_pow_lt_pow_left₀ 2 u0.le (by linarith)
    have := g_anti (by linarith) this u1
    rw [hv] at this
    nlinarith
  · intro h
    rw [one_div_lt_one_div (by positivity) (by positivity)] at h
    have : u < v := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by linarith)
    have := g_anti u0 this (by linarith)
    rw [hv] at this
    nlinarith

theorem splits_unique {p p' : ℝ} (h1 : 1 / 3 < p) (h2 : p < 1 / 2) (h1' : 1 / 3 < p')
    (h2' : p' < 1 / 2) (h : Splits p) (h' : Splits p') : p = p' := by
  have main : ∀ {a b : ℝ}, 1 / 3 < a → b < 1 / 2 → Splits a → Splits b → ¬ a < b := by
    intro a b ha hb sa sb hab
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn hab
    have hq : 0 < q := by
      have : (0 : ℝ) < q := by linarith
      exact_mod_cast this
    have hc : ((q.num.toNat : ℕ) : ℝ) / (q.den : ℕ) = q := by
      have : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
        have := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.le)
        exact_mod_cast this
      rw [this]
      exact_mod_cast q.num_div_den
    have hden : (0 : ℝ) < (q.den : ℕ) := by exact_mod_cast q.den_pos
    have e1 : ((q.den : ℕ) : ℝ) / 3 < (q.num.toNat : ℕ) := by
      have : (1 : ℝ) / 3 < ((q.num.toNat : ℕ) : ℝ) / (q.den : ℕ) := by rw [hc]; linarith
      rw [lt_div_iff₀ hden] at this; linarith
    have e2 : ((q.num.toNat : ℕ) : ℝ) < ((q.den : ℕ) : ℝ) / 2 := by
      have : ((q.num.toNat : ℕ) : ℝ) / (q.den : ℕ) < (1 : ℝ) / 2 := by rw [hc]; linarith
      rw [div_lt_iff₀ hden] at this; linarith
    have s1 := (sa _ _ e1 e2).2 (by rw [hc]; exact q1)
    have s2 := (sb _ _ e1 e2).1 (by rw [hc]; exact q2)
    exact lt_asymm s1 s2
  exact le_antisymm (not_lt.mp (main h1' h2 h' h)) (not_lt.mp (main h1 h2' h h'))

end BallsCross
