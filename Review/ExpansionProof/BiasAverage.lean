module

public import Review.ExpansionProof.BiasWindow

@[expose] public section

/-! # Averaging the bias factor after exponentiation -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset Filter Real Core
open scoped Classical

variable {ι : Type*} {m S : ℕ} {ξ T ε X Y : ℝ}

namespace Bias

theorem sum_error (I : Finset ι) (x y : ι → ℝ) (h : ∀ i ∈ I, |x i - y i| ≤ ε * y i) :
    |(∑ i ∈ I, x i) - (∑ i ∈ I, y i)| ≤ ε * ∑ i ∈ I, y i := by
  rw [← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

theorem div_error (h : |X - Y| ≤ ε * Y) {a : ℝ} (ha : 0 ≤ a) :
    |X / a - Y / a| ≤ ε * (Y / a) := by
  rw [← sub_div, abs_div, abs_of_nonneg ha, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h ha

end Bias

/-- The orientation factor is bounded above and away from zero,
independently of the number of orientations in the average. -/
theorem bias_average_bounds {I : Finset ι} (hi : I.Nonempty) (V : ι → Space m)
    (hs : ∀ i ∈ I, (active (V i)).card ≤ S) (hξ : 0 ≤ ξ) (hT : ξ ≤ T) :
    exp (-(4 * (S : ℝ)^2 * T)) ≤ (∑ i ∈ I, exp (sigma (V i) * ξ)) / I.card ∧
    (∑ i ∈ I, exp (sigma (V i) * ξ)) / I.card ≤ exp (4 * (S : ℝ)^2 * T) := by
  have hc : 0 < (I.card : ℝ) := by exact_mod_cast card_pos.mpr hi
  have h (i) (hi : i ∈ I) : |sigma (V i) * ξ| ≤ 4 * (S : ℝ)^2 * T := by
    rw [abs_mul, abs_of_nonneg hξ]
    exact mul_le_mul (sigma_bound (hs i hi)) hT hξ (by positivity)
  rw [le_div_iff₀ hc, div_le_iff₀ hc]
  constructor
  · rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => exp_le_exp.mpr (abs_le.mp (h i hi)).1
  · rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => exp_le_exp.mpr (abs_le.mp (h i hi)).2

/-- For a family with common support size, gain and fair mass, only the
exponentiated orientation term remains inside the sum. This includes empty
families and arbitrary finite index sets, with multiplicities if desired. -/
theorem bias_family_uniform (S : ℕ) (T L ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → (n : ℝ) * ρ ≤ L * log n → (n : ℝ) * δ^2 ≤ T →
      ∀ {m : ℕ} {ι : Type*} (I : Finset ι) (V : ι → Space m) {s : ℕ} {b g : ℝ},
      s ≤ S → 0 < b →
      (∀ i ∈ I, fair (V i) = b ∧ (active (V i)).card = s ∧ gain (V i) = g) →
      let Y := b^n * exp ((g - s) * (n * ρ)) * ∑ i ∈ I, exp (sigma (V i) * (n * δ^2))
      |(∑ i ∈ I, actual ρ (pos ρ δ) (neg ρ δ) (V i) ^ n) - Y| ≤ ε * Y := by
  filter_upwards [bias_power_uniform S T L ε hε] with n hn
  intro ρ δ hr hr' hd m ι I V s b g hs hb h
  dsimp only
  rw [mul_sum]
  refine Bias.sum_error I _ _ fun i hi => ?_
  obtain ⟨hf, ha, hg⟩ := h i hi
  have hp := hn (V i) (ha.le.trans hs) (by rwa [hf]) ρ δ hr hr' hd
  rw [hf, biasExponent, ha, hg, exp_add, ← mul_assoc] at hp
  have hy : 0 < b^n * exp ((g - s) * (n * ρ)) * exp (sigma (V i) * (n * δ^2)) := by
    positivity
  rw [div_sub_one hy.ne', abs_div, abs_of_pos hy, div_le_iff₀ hy] at hp
  exact hp

end FiniteMath.Boundary.Expansion
end
