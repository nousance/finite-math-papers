module

public import Review.ExpansionProof.BiasLate

@[expose] public section

/-!
# The logarithmic window and its centered limits in §18

The support, orientation and ambient dimension may all vary with n.
For a fixed type, centering at any multiple of log n gives a power of n
and an explicit limiting factor.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset Core Filter Topology
open scoped Classical

variable {ρ δ : ℕ → ℝ}

/-- The scaled log error tends to zero and the multiplicative ratio tends
to one along every admissible sequence, including varying signed types. -/
theorem bias_limits {m : ℕ → ℕ} (V : ∀ n, Space (m n)) {S : ℕ} {L T : ℝ}
    (hs : ∀ᶠ n : ℕ in atTop, (active (V n)).card ≤ S)
    (hf : ∀ᶠ n : ℕ in atTop, 0 < fair (V n))
    (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n)
    (hw : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ρ n ≤ L * Real.log n)
    (hd : ∀ᶠ n : ℕ in atTop, (n : ℝ) * δ n ^ 2 ≤ T) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * Real.log (actual (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n)) (V n) / fair (V n)) -
      biasExponent (V n) (n * ρ n) (n * δ n ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ =>
      actual (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n)) (V n) ^ n /
      (fair (V n) ^ n * Real.exp (biasExponent (V n) (n * ρ n) (n * δ n ^ 2)))) atTop (𝓝 1) := by
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hs, hf, hr, hw, hd, bias_log_uniform S T L _ (half_pos hε)]
      with n h₁ h₂ h₃ h₄ h₅ hn
    rw [Real.dist_eq, sub_zero]
    exact (hn (V n) h₁ h₂ _ _ h₃ h₄ h₅).2.trans_lt (half_lt_self hε)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hs, hf, hr, hw, hd, bias_power_uniform S T L _ (half_pos hε)]
      with n h₁ h₂ h₃ h₄ h₅ hn
    rw [Real.dist_eq]
    exact (hn (V n) h₁ h₂ _ _ h₃ h₄ h₅).trans_lt (half_lt_self hε)

/-- At nρ = a log n + y + o(1), the power of n is a(g − s) and the
remaining factor tends to exp((g − s)y + σ ξ). -/
theorem bias_centered {m : ℕ} {V : Space m} {a y ξ : ℝ}
    (hf : 0 < fair V) (hr : ∀ᶠ n : ℕ in atTop, 0 ≤ ρ n)
    (hw : Tendsto (fun n : ℕ => (n : ℝ) * ρ n - a * Real.log n) atTop (𝓝 y))
    (hd : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ =>
      actual (ρ n) (pos (ρ n) (δ n)) (neg (ρ n) (δ n)) V ^ n /
      (fair V ^ n * (n : ℝ) ^ (a * (gain V - (active V).card))))
      atTop (𝓝 (Real.exp (biasExponent V y ξ))) := by
  have hl : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ρ n ≤ (a + 1) * Real.log n := by
    filter_upwards [hw.eventually_le_const (show y < y + 1 by linarith),
      Bias.log_eventually_ge (y + 1)] with n hn hlog
    linarith
  have h := (bias_limits (m := fun _ => m) (fun _ => V)
    (Eventually.of_forall fun _ => le_refl _) (Eventually.of_forall fun _ => hf)
    hr hl (hd.eventually_le_const (show ξ < ξ + 1 by linarith))).2
  have he : Tendsto (fun n : ℕ =>
      Real.exp (biasExponent V (n * ρ n - a * Real.log n) (n * δ n ^ 2)))
      atTop (𝓝 (Real.exp (biasExponent V y ξ))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      ((hw.const_mul (gain V - (active V).card)).add (hd.const_mul (sigma V)))
  have hh := h.mul he
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by positivity
  have heq : biasExponent V (n * ρ n - a * Real.log n) (n * δ n ^ 2) =
      biasExponent V (n * ρ n) (n * δ n ^ 2) - Real.log n * (a * (gain V - (active V).card)) := by
    unfold biasExponent
    ring
  rw [heq, Real.exp_sub, Real.rpow_def_of_pos hn']
  field_simp

end FiniteMath.Boundary.Expansion
end
