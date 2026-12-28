module

public import Review.ExpansionProof.MetricProbability

@[expose] public section

/-! # Metric separation at all moderate orders, with one modular exception -/

noncomputable section
namespace FiniteMath.Boundary

open Filter
open FiniteMath.Review.ExpansionIndex

private theorem metric_costs_eventually {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ m : ℕ in atTop,
      Real.exp (-(c₁ * m)) + (Real.exp (-(1 / 8 : ℝ) * m) + Real.exp (-(1 / 4 * m))) ≤
      Real.exp (-(c' * m)) := by
  let a := min c₁ (1 / 8 : ℝ)
  have ha : 0 < a := lt_min hc₁ (by norm_num)
  have ha₁ : a ≤ c₁ := min_le_left _ _
  have ha₂ : a ≤ 1 / 8 := min_le_right _ _
  refine ⟨a / 2, half_pos ha, ?_⟩
  have hlarge : ∀ᶠ m : ℕ in atTop, 4 / a ≤ (m : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with m hm
  have h₁ : Real.exp (-(c₁ * m)) ≤ Real.exp (-(a * m)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha₁ (Nat.cast_nonneg _)))
  have h₂ : Real.exp (-(1 / 8 : ℝ) * m) ≤ Real.exp (-(a * m)) := by
    rw [neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ha₂ (Nat.cast_nonneg _)))
  have h₃ : Real.exp (-(1 / 4 * m)) ≤ Real.exp (-(a * m)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (ha₂.trans (by norm_num))
      (Nat.cast_nonneg _)))
  have hfac : 3 ≤ Real.exp (a / 2 * m) := by
    linarith only [(div_le_iff₀ ha).mp hm, Real.add_one_le_exp (a / 2 * m)]
  calc
    _ ≤ 3 * Real.exp (-(a * m)) := by linarith only [h₁, h₂, h₃]
    _ ≤ Real.exp (a / 2 * m) * Real.exp (-(a * m)) :=
      mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Uniform separation with the order cutoff already small enough for the
conditional Fourier estimate. All constants precede the choice of laws. -/
theorem eventually_metric_bound_strict {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hbad : ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ,
      0 ≤ r → 1 / 4 ≤ p → 1 / 4 ≤ b → r ≤ 3 / 5 → p ≤ 3 / 5 → b ≤ 3 / 5 → r + p + b = 1 →
      prob (m := m) (l := m + 1) r p b (modularBad r p b c₀) ≤ Real.exp (-(c₁ * m))) :
    ∃ c₂ c₃ c' : ℝ, 0 < c₂ ∧ 0 < c₃ ∧ 0 < c' ∧ c₂ < c₃ / 8 ∧
      ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ,
        0 ≤ r → 1 / 4 ≤ p → 1 / 4 ≤ b → r ≤ 3 / 5 → p ≤ 3 / 5 → b ≤ 3 / 5 → r + p + b = 1 →
        prob (m := m) (l := m + 1) r p b (metricBad c₂ c₃) ≤ Real.exp (-(c' * m)) := by
  obtain ⟨α, hα, hsparse⟩ := Sparse.eventually_bounded_order 1024 (by decide)
  obtain ⟨c', hc', hcost⟩ := metric_costs_eventually hc₁
  let c₃ := min (1 / 536870912 : ℝ) (α / 1048576)
  have hc₃ : 0 < c₃ := lt_min (by norm_num) (by positivity)
  have hcut : 1048576 * c₃ ≤ α := by
    have h : c₃ ≤ α / 1048576 := min_le_right _ _
    linarith only [h]
  let c₂ := min (min c₀ (1 / 4 : ℝ)) (c₃ / 16)
  have hc₂ : 0 < c₂ := lt_min (lt_min hc₀ (by norm_num)) (by positivity)
  have h₂₀ : c₂ ≤ c₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : c₂ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have h₂₃ : c₂ < c₃ / 8 := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hc₃])
  refine ⟨c₂, c₃, c', hc₂, hc₃, hc', h₂₃, ?_⟩
  filter_upwards [hbad, hsparse, hcost] with m hbad' hsparse' hcost'
  intro r p b hr hp hb hr' hp' hb' hsum
  have hp₀ : 0 ≤ p := le_trans (by norm_num) hp
  have hb₀ : 0 ≤ b := le_trans (by norm_num) hb
  have hs := hsparse' (m + 1) ⌊α * m⌋₊ (Nat.le_succ m)
    (Nat.floor_le (by positivity)) r p b hr hp₀ hb₀ hr' hp' hb' hsum
  refine (Metric.finite_metric_bound m (m + 1) (Nat.le_succ m) h₂₀ hcut h₂ (min_le_left _ _)
    hr hp₀ hb₀ hsum).trans ?_
  exact (add_le_add (hbad' r p b hr hp hb hr' hp' hb' hsum) (add_le_add hs le_rfl)).trans hcost'

/-- The metric estimate for all primitive annihilators of orders between
three and exp(c₂ m), on full rational row rank. -/
theorem eventually_metric_bound {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hbad : ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ,
      0 ≤ r → 1 / 4 ≤ p → 1 / 4 ≤ b → r ≤ 3 / 5 → p ≤ 3 / 5 → b ≤ 3 / 5 → r + p + b = 1 →
      prob (m := m) (l := m + 1) r p b (modularBad r p b c₀) ≤ Real.exp (-(c₁ * m))) :
    ∃ c₂ c₃ c' : ℝ, 0 < c₂ ∧ 0 < c₃ ∧ 0 < c' ∧
      ∀ᶠ m : ℕ in atTop, ∀ r p b : ℝ,
        0 ≤ r → 1 / 4 ≤ p → 1 / 4 ≤ b → r ≤ 3 / 5 → p ≤ 3 / 5 → b ≤ 3 / 5 → r + p + b = 1 →
        prob (m := m) (l := m + 1) r p b (metricBad c₂ c₃) ≤ Real.exp (-(c' * m)) := by
  obtain ⟨c₂, c₃, c', h₂, h₃, h', _, h⟩ := eventually_metric_bound_strict hc₀ hc₁ hbad
  exact ⟨c₂, c₃, c', h₂, h₃, h', h⟩

end FiniteMath.Boundary
end
