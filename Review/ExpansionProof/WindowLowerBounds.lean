module

public import Review.ExpansionProof.WindowDefs
public import Review.ExpansionProof.BiasLate
public import Review.NearFair.Profiles.AnalysisPolynomial

@[expose] public section

/-! # Uniform lower estimates for the mass of a family of fixed support -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window

open Finset Filter Real Core Correction
open scoped Classical

namespace LowerBound

/-- A common lower placement estimate for all support sizes up to S. -/
theorem choose_bound (j S : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ S, (n : ℝ)^s ≤
      2 * (S.factorial : ℝ) * ((n - j).choose s : ℝ) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ s ∈ range (S + 1), (n : ℝ)^s ≤
      2 * (S.factorial : ℝ) * ((n - j).choose s : ℝ) := by
    rw [Finset.eventually_all]
    intro s hs
    have hf : 0 < (s.factorial : ℝ) := by positivity
    have ht := NearFair.Profiles.tendsto_shifted_choose_div_pow j s
    have he : (1 : ℝ) / (2 * s.factorial) < 1 / s.factorial :=
      one_div_lt_one_div_of_lt hf (by linarith)
    filter_upwards [eventually_ge_atTop 1, ht.eventually (lt_mem_nhds he)] with n hn h₁
    have hn' : 0 < (n : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at h₁
    have hs' : s ≤ S := Nat.lt_succ_iff.mp (mem_range.mp hs)
    exact h₁.le.trans (by gcongr)
  simpa only [mem_range, Nat.lt_succ_iff] using h

/-- Combine the early and late estimates with the same slack as the
discarded terms. Every space is tested in its original orientation. -/
theorem pointwise (S : ℕ) (T : ℝ) :
    ∃ M w : ℝ, 0 < M ∧ 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ w → (n : ℝ) * δ^2 ≤ T →
      (∀ {m : ℕ} (V : Space m), 0 ≤ power n ρ δ V) ∧
      ∀ {m : ℕ} (V : Space m), (active V).card ≤ S → 0 < fair V →
        fair V ^ n * exp ((gain V - (active V).card) * (n * ρ)) * exp (-slack n ρ) ≤
          M * power n ρ δ V := by
  obtain ⟨M, hM, hEarly⟩ := bias_power_early S T
  obtain ⟨w, hw, hLate⟩ := bias_power_late S T (1 / 12) (by norm_num)
  refine ⟨max M 1, min w 1, lt_max_of_lt_left hM, by positivity, ?_⟩
  filter_upwards [hEarly, hLate, Bias.sq_eventually_le T (show (0 : ℝ) < 1 / 4 by norm_num)]
    with n he hl hδ
  intro ρ δ hr hr' hd
  obtain ⟨hrw, hr1⟩ := le_min_iff.mp hr'
  have ha : |δ| ≤ 1 / 2 := abs_le_of_sq_le_sq (by linarith [hδ δ hd]) (by norm_num)
  have hp {m : ℕ} (V : Space m) : 0 ≤ power n ρ δ V := by
    apply pow_nonneg
    apply sum_nonneg
    intro x _
    exact ite_nonneg (colMass_nonneg hr (pos_nonneg hr1 ha) (neg_nonneg hr1 ha) x) le_rfl
  refine ⟨hp, ?_⟩
  intro m V hs hf
  by_cases h : (n : ℝ) * ρ ≤ log n
  · rw [slack, ite_eq_left h, neg_zero, exp_zero, mul_one]
    have hh := (div_le_iff₀ hM).mp (he V hs hf ρ δ hr h hd).1
    rw [mul_comm _ M] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp V))
  · rw [slack, ite_eq_right h, mul_assoc, ← exp_add, ← sub_eq_add_neg, ← sub_mul]
    exact (hl V hs hf ρ δ hr hrw (le_of_not_ge h) hd).1.trans
      (le_mul_of_one_le_left (hp V) (le_max_right _ _))

/-- Every family of this gain with at least one member on each s-element
support supplies at least the requested scale. -/
theorem family (d j S : ℕ) (T : ℝ) :
    ∃ C w : ℝ, 0 < C ∧ 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ w → (n : ℝ) * δ^2 ≤ T →
      (∀ V : Space (n - j), 0 ≤ power n ρ δ V) ∧
      ∀ (s : ℕ) (g : ℝ) (F : Finset (Space (n - j))), s ≤ S → (n - j).choose s ≤ F.card →
        (∀ V ∈ F, fair V = cutoff d ∧ (active V).card = s ∧ gain V = g) →
        scale d n ρ s g * exp (-slack n ρ) ≤ C * ∑ V ∈ F, power n ρ δ V := by
  obtain ⟨M, w, hM, hw, hmass⟩ := pointwise S T
  let K := 2 * (S.factorial : ℝ)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K * M, w, mul_pos hK hM, hw, ?_⟩
  filter_upwards [eventually_ge_atTop 1, choose_bound j S, hmass] with n hn hcount h
  intro ρ δ hr hr' hd
  obtain ⟨hpos, hl⟩ := h ρ δ hr hr' hd
  refine ⟨fun V => hpos V, ?_⟩
  intro s g F hs hf hv
  have hn' : 0 < (n : ℝ) := by positivity
  have hc : 0 < cutoff d := by unfold cutoff; positivity
  let B := cutoff d ^ n * exp ((g - s) * (n * ρ)) * exp (-slack n ρ)
  have hb : 0 < B := by unfold B; positivity
  have hsum : (F.card : ℝ) * B ≤ M * ∑ V ∈ F, power n ρ δ V := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun V hV => ?_
    obtain ⟨he, ha, hg⟩ := hv V hV
    have hv' := hl V (ha.le.trans hs) (he.symm ▸ hc)
    rw [he, ha, hg] at hv'
    exact hv'
  calc
    _ = (n : ℝ)^s * B := by
      rw [scale, exp_add, exp_natCast_mul, exp_log hn']
      unfold B
      ring
    _ ≤ (K * F.card) * B := mul_le_mul_of_nonneg_right
      ((hcount s hs).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) hK.le)) hb.le
    _ = K * (F.card * B) := mul_assoc _ _ _
    _ ≤ _ := by rw [mul_assoc K M]; exact mul_le_mul_of_nonneg_left hsum hK.le

end LowerBound
end FiniteMath.Boundary.Expansion.Window
end
