module

public import Review.ExpansionProof.WindowDefs
public import Review.ExpansionProof.BiasLate

@[expose] public section

/-! # Uniform power bounds including the shifted column count -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Window.UpperBounds

open Finset Filter Real Core Correction
open scoped Classical

/-- Multiply the single-space estimate by the polynomial factor for its
support. One density window and constant work for both n and n-1 trials. -/
theorem power_estimate (S : ℕ) (T : ℝ) :
    ∃ C w : ℝ, 0 < C ∧ 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ,
      0 ≤ ρ → ρ ≤ w → (n:ℝ)*δ^2 ≤ T →
      ∀ {m d : ℕ} (V : Space m), (active V).card ≤ S → fair V = cutoff d →
        ∀ k : ℕ, n-1 ≤ k → k ≤ n →
          (n:ℝ)^(active V).card * |power k ρ δ V| ≤
            C * scale d n ρ (active V).card (gain V) * exp (slack n ρ) := by
  obtain ⟨M, hM, hearly⟩ := bias_power_early S T
  obtain ⟨w, hw, hlate⟩ := bias_power_late S T (1/12) (by norm_num)
  obtain ⟨u, hu, hshift⟩ := bias_power_shift S T
  have hR := half_pos (Bias.radius_pos S)
  let K := (2:ℝ) * 2^S
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K * max M 1, min (Bias.radius S / 2) (min w u), by positivity,
    lt_min hR (lt_min hw hu), ?_⟩
  filter_upwards [hearly, hlate, hshift, Bias.sq_eventually_le T hR, eventually_gt_atTop 0]
    with n hn₀ hn₁ hn₂ hn₃ hn ρ δ hρ hρ' hδ
  intro m d V hs hf k hk hk'
  obtain ⟨hr, hwu⟩ := le_min_iff.mp hρ'
  obtain ⟨hw', hu'⟩ := le_min_iff.mp hwu
  have hf' : 0 < fair V := by rw [hf]; unfold cutoff; positivity
  have ha := Bias.actual_pos (δ := δ) hs hf' hρ
    ((add_le_add hr (hn₃ δ hδ)).trans_eq (add_halves _))
  have hk₀ : |power k ρ δ V| ≤ K * power n ρ δ V := by
    rw [abs_of_pos (show 0 < power k ρ δ V from pow_pos ha _)]
    exact (div_le_iff₀ (pow_pos ha n)).mp (hn₂ V hs hf' ρ δ hρ hu' hδ k hk hk').2
  let t := (gain V - (active V).card) * (n * ρ)
  have hn₄ : power n ρ δ V ≤ max M 1 * fair V ^ n * exp t * exp (slack n ρ) := by
    by_cases h : (n:ℝ) * ρ ≤ log n
    · rw [slack, ite_eq_left h, exp_zero, mul_one]
      refine (hn₀ V hs hf' ρ δ hρ h hδ).2.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hf'.le n)) (exp_pos _).le
    · rw [slack, ite_eq_right h]
      refine (hn₁ V hs hf' ρ δ hρ hw' (le_of_not_ge h) hδ).2.trans ?_
      rw [add_mul, exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (pow_nonneg hf'.le n) (le_max_right _ _)) (exp_pos _).le)
        (exp_pos _).le
  rw [hf] at hn₄
  refine (mul_le_mul_of_nonneg_left
    (hk₀.trans (mul_le_mul_of_nonneg_left hn₄ hK.le))
      (by positivity : 0 ≤ (n:ℝ)^(active V).card)).trans_eq ?_
  rw [scale, exp_add, exp_natCast_mul, exp_log (by positivity : 0 < (n:ℝ))]
  unfold t
  ring

end FiniteMath.Boundary.Expansion.Window.UpperBounds
end
