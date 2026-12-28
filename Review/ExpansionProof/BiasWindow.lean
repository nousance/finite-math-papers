module

public import Review.ExpansionProof.BiasTransfer
public import Review.NearFair.Profiles.AnalysisLogWindow

@[expose] public section

/-! # Uniform asymptotics in the logarithmic window -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset Core Filter Topology
open scoped Classical
open _root_.NearFair.Profiles

namespace Bias

theorem log_eventually_ge (t : ℝ) : ∀ᶠ n : ℕ in atTop, t ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop t)

theorem sq_eventually_le (T : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, (n : ℝ) * δ^2 ≤ T → δ^2 ≤ a := by
  have hz : Tendsto (fun n : ℕ => T / n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_nat_inv.const_mul T
  filter_upwards [eventually_ge_atTop 1, hz.eventually (gt_mem_nhds ha)] with n hn ht
  intro δ hd
  have hn' : 0 < (n : ℝ) := by positivity
  exact ((le_div_iff₀ hn').mpr (by rwa [mul_comm])).trans ht.le

theorem window_small (S : ℕ) (T L ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → (n : ℝ) * ρ ≤ L * Real.log n →
      (n : ℝ) * δ^2 ≤ T →
      ρ + δ^2 ≤ radius S ∧
      constant S * (n * ρ^2 + n * ρ * δ^2 + n * δ^4) ≤ ε := by
  let M := |L| + |T|
  have h₁ : Tendsto (fun n : ℕ => M * (Real.log n / n)) atTop (𝓝 0) := by
    simpa using tendsto_log_nat_div_nat.const_mul M
  have h₂ : Tendsto (fun n : ℕ => constant S * M^2 * (Real.log n ^ 2 / n)) atTop (𝓝 0) := by
    simpa using tendsto_log_sq_nat_div_nat.const_mul (constant S * M^2)
  filter_upwards [eventually_ge_atTop 1, log_eventually_ge 1,
    h₁.eventually (gt_mem_nhds (radius_pos S)), h₂.eventually (gt_mem_nhds hε)]
    with n hn hl hsmall herr
  intro ρ δ hr hr' hd
  have hn' : 0 < (n : ℝ) := by positivity
  have h : (n : ℝ) * (ρ + δ^2) ≤ M * Real.log n := by
    rw [mul_add, show M = _ from rfl, add_mul]
    exact add_le_add (hr'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))
      ((hd.trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _) hl))
  constructor
  · refine le_trans ?_ hsmall.le
    rw [← mul_div_assoc, le_div_iff₀ hn', mul_comm]
    exact h
  · refine le_trans ?_ herr.le
    calc
      _ = constant S * ((n : ℝ) * error ρ δ) := by unfold error; ring
      _ ≤ constant S * (n * (ρ + δ^2)^2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (error_le_sq hr _) hn'.le) (constant_pos S).le
      _ = constant S * ((n * (ρ + δ^2))^2 / n) := by field_simp
      _ ≤ constant S * ((M * Real.log n)^2 / n) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) h 2) hn'.le) (constant_pos S).le
      _ = _ := by rw [mul_pow]; ring

theorem orientation_error {m S : ℕ} {V : Space m} (hs : (active V).card ≤ S)
    (lam : ℝ) {ξ T : ℝ} (hξ : 0 ≤ ξ) (hT : ξ ≤ T) :
    |biasExponent V lam ξ - (gain V - (active V).card) * lam| ≤ 4 * (S : ℝ)^2 * |T| := by
  rw [biasExponent, add_sub_cancel_left, abs_mul, abs_of_nonneg hξ]
  exact mul_le_mul (sigma_bound hs) (hT.trans (le_abs_self _)) hξ (by positivity)

end Bias

/-- Uniform o(1) for the scaled log, with no restriction on the ambient
dimension or orientation beyond the number of active labels. -/
theorem bias_log_uniform (S : ℕ) (T L ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} (V : Space m), (active V).card ≤ S → 0 < fair V →
      ∀ ρ δ : ℝ, 0 ≤ ρ → (n : ℝ) * ρ ≤ L * Real.log n → (n : ℝ) * δ^2 ≤ T →
        0 < actual ρ (pos ρ δ) (neg ρ δ) V ∧
        |(n : ℝ) * Real.log (actual ρ (pos ρ δ) (neg ρ δ) V / fair V) -
          biasExponent V (n * ρ) (n * δ^2)| ≤ ε := by
  filter_upwards [Bias.window_small S T L ε hε] with n hn
  intro m V hs hf ρ δ hr hr' hd
  obtain ⟨h, he⟩ := hn ρ δ hr hr' hd
  exact ⟨Bias.actual_pos hs hf hr h, (bias_log_scaled n hs hf hr h).trans he⟩

/-- Uniform relative error after exponentiation. The orientation enters
through exp(σ ξ) inside the leading term. -/
theorem bias_power_uniform (S : ℕ) (T L ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} (V : Space m), (active V).card ≤ S → 0 < fair V →
      ∀ ρ δ : ℝ, 0 ≤ ρ → (n : ℝ) * ρ ≤ L * Real.log n → (n : ℝ) * δ^2 ≤ T →
        |actual ρ (pos ρ δ) (neg ρ δ) V ^ n /
          (fair V ^ n * Real.exp (biasExponent V (n * ρ) (n * δ^2))) - 1| ≤ ε := by
  filter_upwards [bias_log_uniform S T L (min 1 (ε / 2)) (by positivity)] with n hn
  intro m V hs hf ρ δ hr hr' hd
  obtain ⟨ha, he⟩ := hn V hs hf ρ δ hr hr' hd
  rw [Bias.actual_power_ratio ha hf]
  have h := le_min_iff.mp he
  exact (Real.abs_exp_sub_one_le h.1).trans (by linarith [h.2])

/-- Uniform two-sided comparison up to the first log n zeros in expectation. -/
theorem bias_power_early (S : ℕ) (T : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} (V : Space m),
      (active V).card ≤ S → 0 < fair V → ∀ ρ δ : ℝ,
      0 ≤ ρ → (n : ℝ) * ρ ≤ Real.log n → (n : ℝ) * δ^2 ≤ T →
        fair V ^ n * Real.exp ((gain V - (active V).card) * (n * ρ)) / M ≤
          actual ρ (pos ρ δ) (neg ρ δ) V ^ n ∧
        actual ρ (pos ρ δ) (neg ρ δ) V ^ n ≤
          M * fair V ^ n * Real.exp ((gain V - (active V).card) * (n * ρ)) := by
  let C := 1 + 4 * (S : ℝ)^2 * |T|
  refine ⟨Real.exp C, Real.exp_pos _, ?_⟩
  filter_upwards [bias_log_uniform S T 1 1 zero_lt_one] with n hn
  intro m V hs hf ρ δ hr hr' hd
  obtain ⟨ha, he⟩ := hn V hs hf ρ δ hr (by simpa using hr') hd
  have h := Bias.orientation_error hs (n * ρ) (by positivity) hd
  have hp := Bias.actual_power_bounds ha hf ((abs_sub_le _ _ _).trans (add_le_add he h))
  simpa only [C, Real.exp_sub, Real.exp_add, mul_div_assoc, mul_left_comm, mul_comm, mul_assoc] using hp

/-- One fixed density window controls the ratio of consecutive powers,
including the opposite side of a matrix with gap one. -/
theorem bias_power_shift (S : ℕ) (T : ℝ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} (V : Space m),
      (active V).card ≤ S → 0 < fair V → ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ^2 ≤ T → ∀ k : ℕ, n - 1 ≤ k → k ≤ n →
        let A := actual ρ (pos ρ δ) (neg ρ δ) V
        1 ≤ A^k / A^n ∧ A^k / A^n ≤ 2 * 2^S := by
  refine ⟨Bias.radius S / 2, half_pos (Bias.radius_pos _), ?_⟩
  filter_upwards [Bias.sq_eventually_le T (half_pos (Bias.radius_pos S))] with n hn
  intro m V hs hf ρ δ hr hr' hd k hk hk'
  have hδ := hn δ hd
  have h : ρ + δ^2 ≤ Bias.radius S := by linarith
  have ha : |δ| ≤ 1 / 2 :=
    abs_le_of_sq_le_sq (by linarith [Bias.radius_le S]) (by norm_num)
  exact bias_shift_estimate hs hf hr h ha hk hk'

end FiniteMath.Boundary.Expansion
end
