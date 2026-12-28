module

public import Review.ExpansionProof.BiasWindow

@[expose] public section

/-! # Uniform exponential comparison beyond the logarithmic window -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset Core Filter Topology
open scoped Classical

/-- Beyond log n the log-ratio remainder can be absorbed by an arbitrarily
small fraction of nρ. The density threshold is independent of n and V. -/
theorem bias_log_late (S : ℕ) (T ε : ℝ) (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} (V : Space m),
      (active V).card ≤ S → 0 < fair V → ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ ρ₀ → Real.log n ≤ (n : ℝ) * ρ → (n : ℝ) * δ^2 ≤ T →
        0 < actual ρ (pos ρ δ) (neg ρ δ) V ∧
        |(n : ℝ) * Real.log (actual ρ (pos ρ δ) (neg ρ δ) V / fair V) -
          biasExponent V (n * ρ) (n * δ^2)| ≤ ε * (n * ρ) := by
  have hc := Bias.constant_pos S
  have hr₀ := Bias.radius_pos S
  refine ⟨min (Bias.radius S / 2) (ε / (4 * Bias.constant S)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, Bias.log_eventually_ge T] with n hn hl
  intro m V hs hf ρ δ hr hr' hlam hd
  have hn' : 0 < (n : ℝ) := by positivity
  have hd' : δ^2 ≤ ρ := le_of_mul_le_mul_left ((hd.trans hl).trans hlam) hn'
  obtain ⟨hr₁, hr₂⟩ := le_min_iff.mp hr'
  have h : ρ + δ^2 ≤ Bias.radius S := by linarith
  refine ⟨Bias.actual_pos hs hf hr h, (bias_log_scaled n hs hf hr h).trans ?_⟩
  have he : 4 * Bias.constant S * ρ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hr₂
  calc
    _ = Bias.constant S * (n * Bias.error ρ δ) := by unfold Bias.error; ring
    _ ≤ Bias.constant S * (n * (ρ + δ^2)^2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Bias.error_le_sq hr _) hn'.le) hc.le
    _ ≤ Bias.constant S * (n * (2 * ρ)^2) := by
      gcongr
      linarith
    _ = (4 * Bias.constant S * ρ) * (n * ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

/-- After absorbing the bounded orientation term as well, the two
exponential bounds depend only on the support size and the one-zero gain. -/
theorem bias_power_late (S : ℕ) (T ε : ℝ) (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} (V : Space m),
      (active V).card ≤ S → 0 < fair V → ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ ρ₀ → Real.log n ≤ (n : ℝ) * ρ → (n : ℝ) * δ^2 ≤ T →
        fair V ^ n * Real.exp (((gain V - (active V).card) - ε) * (n * ρ)) ≤
          actual ρ (pos ρ δ) (neg ρ δ) V ^ n ∧
        actual ρ (pos ρ δ) (neg ρ δ) V ^ n ≤
          fair V ^ n * Real.exp (((gain V - (active V).card) + ε) * (n * ρ)) := by
  obtain ⟨ρ₀, hρ, h⟩ := bias_log_late S T (ε / 2) (half_pos hε)
  refine ⟨ρ₀, hρ, ?_⟩
  filter_upwards [h, Bias.log_eventually_ge (4 * (S : ℝ)^2 * |T| / (ε / 2))] with n hn hl
  intro m V hs hf ρ δ hr hr' hlam hd
  obtain ⟨ha, he⟩ := hn V hs hf ρ δ hr hr' hlam hd
  have hb : 4 * (S : ℝ)^2 * |T| ≤ ε / 2 * (n * ρ) := by
    rw [mul_comm (ε / 2)]
    exact (div_le_iff₀ (half_pos hε)).mp (hl.trans hlam)
  have ho := (Bias.orientation_error hs (n * ρ) (by positivity) hd).trans hb
  have hp := Bias.actual_power_bounds ha hf ((abs_sub_le _ _ _).trans (add_le_add he ho))
  rw [sub_mul, add_mul]
  rwa [← add_mul, add_halves] at hp

end FiniteMath.Boundary.Expansion
end
