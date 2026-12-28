module

public import Review.ExpansionProof.BiasEstimate
public import Review.NearFair.Profiles.AnalysisBasic

@[expose] public section

/-! # Uniform log-ratio expansion for the biased law -/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset Core
open scoped Classical

variable {m S : ℕ} {V : Space m} {ρ δ : ℝ}

/-- Exponent in §18, with λ measuring zeros and ξ measuring sign bias. -/
def biasExponent (V : Space m) (lam ξ : ℝ) : ℝ :=
  (gain V - (active V).card) * lam + sigma V * ξ

namespace Bias

def radius (S : ℕ) : ℝ := 1 / (2 * bound S)

def constant (S : ℕ) : ℝ := 4 * (bound S)^2 + 2 * bound S

theorem radius_pos (S : ℕ) : 0 < radius S :=
  one_div_pos.mpr (mul_pos (by norm_num) (bound_pos S))

theorem constant_pos (S : ℕ) : 0 < constant S := by
  have := bound_pos S
  unfold constant
  positivity

theorem radius_le (S : ℕ) : radius S ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [one_le_bound S])

theorem inside (hr : 0 ≤ ρ) (h : ρ + δ^2 ≤ radius S) :
    ρ ≤ 1 ∧ |δ| ≤ 1 := by
  have hl := h.trans (radius_le S)
  exact ⟨by nlinarith [sq_nonneg δ], abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

theorem ratio_small (hs : (active V).card ≤ S) (hf : 0 < fair V)
    (hr : 0 ≤ ρ) (h : ρ + δ^2 ≤ radius S) :
    |actual ρ (pos ρ δ) (neg ρ δ) V / fair V - 1| ≤ 1 / 2 := by
  obtain ⟨hr', hd⟩ := inside hr h
  have hb := bound_pos S
  refine (ratio_near_one hs hf hr hr' hd).trans ?_
  rw [radius, le_div_iff₀ (by positivity)] at h
  linarith

theorem actual_lower (hs : (active V).card ≤ S) (hf : 0 < fair V)
    (hr : 0 ≤ ρ) (h : ρ + δ^2 ≤ radius S) :
    fair V / 2 ≤ actual ρ (pos ρ δ) (neg ρ δ) V := by
  have hl := (abs_le.mp (ratio_small hs hf hr h)).1
  have hu : 1 / 2 ≤ actual ρ (pos ρ δ) (neg ρ δ) V / fair V := by linarith
  simpa only [one_div, inv_mul_eq_div] using (le_div_iff₀ hf).mp hu

theorem actual_pos (hs : (active V).card ≤ S) (hf : 0 < fair V)
    (hr : 0 ≤ ρ) (h : ρ + δ^2 ≤ radius S) :
    0 < actual ρ (pos ρ δ) (neg ρ δ) V :=
  (half_pos hf).trans_le (actual_lower hs hf hr h)

end Bias

/-- For all dimensions and orientations, a quadratic zero error, a mixed
error and a quartic bias error suffice. Only the active support bound enters
the radius and constant. -/
theorem bias_log_estimate (hs : (active V).card ≤ S) (hf : 0 < fair V)
    (hr : 0 ≤ ρ) (h : ρ + δ^2 ≤ Bias.radius S) :
    |Real.log (actual ρ (pos ρ δ) (neg ρ δ) V / fair V) - biasExponent V ρ (δ^2)| ≤
      Bias.constant S * (ρ^2 + ρ * δ^2 + δ^4) := by
  obtain ⟨hr', hd⟩ := Bias.inside hr h
  let x := actual ρ (pos ρ δ) (neg ρ δ) V / fair V - 1
  have hx := Bias.ratio_near_one hs hf hr hr' hd
  have hx₂ : x^2 ≤ (Bias.bound S)^2 * (2 * Bias.error ρ δ) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hx 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (Bias.sq_le_error _ _) (sq_nonneg _)
  have hlog := NearFair.Profiles.abs_log_one_add_sub_le (Bias.ratio_small hs hf hr h)
  rw [add_sub_cancel] at hlog
  have happ : |x - biasExponent V ρ (δ^2)| ≤ Bias.bound S * (2 * Bias.error ρ δ) := by
    dsimp only [x, biasExponent]
    rw [sub_sub, ← add_assoc]
    exact bias_actual_estimate hs hf hr hr' hd
  refine (abs_sub_le _ x _).trans ((add_le_add hlog happ).trans ?_)
  change 2 * x^2 + _ ≤ _
  unfold Bias.constant Bias.error at *
  linarith

/-- Scaled log estimate at exponent n. The ambient dimension may vary
independently of n. -/
theorem bias_log_scaled (n : ℕ) (hs : (active V).card ≤ S) (hf : 0 < fair V)
    (hr : 0 ≤ ρ) (h : ρ + δ^2 ≤ Bias.radius S) :
    |(n : ℝ) * Real.log (actual ρ (pos ρ δ) (neg ρ δ) V / fair V) -
        biasExponent V (n * ρ) (n * δ^2)| ≤
      Bias.constant S * (n * ρ^2 + n * ρ * δ^2 + n * δ^4) := by
  have hx : biasExponent V (n * ρ) (n * δ^2) = n * biasExponent V ρ (δ^2) := by
    unfold biasExponent
    ring
  rw [hx, ← mul_sub, abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (bias_log_estimate hs hf hr h) (Nat.cast_nonneg n)).trans_eq ?_
  ring

end FiniteMath.Boundary.Expansion
end
