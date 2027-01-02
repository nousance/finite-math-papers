module

public import Review.BallsWeightsProof.Answer

@[expose] public section

/-! Toward Theorem 1.1: the size of the largest ball. -/

noncomputable section
namespace BallsLeaders
open Finset BallsBalance BallsWeights Filter Topology
open scoped Classical Real
open BallsRect (A Q P)

variable {r : ℕ}

/-- The leading term of B_r(X₀) in display (1). -/
def leading (r n : ℕ) : ℝ :=
  (2 - if r = 1 then 1 else 0) / r.factorial * (((r : ℝ) + 1) ^ (((r : ℝ) + 1) / 2) / (π * n) ^ r) * (((r : ℝ) + 1) * 2 ^ r) ^ n

theorem leading_eq (r n : ℕ) (hn : 1 ≤ n) : leading r n = lead r * (KK r ^ n *
    (((2 * π * n) ^ (-(r : ℝ) / 2) * (cov (A r)).det ^ (-(1 : ℝ) / 2)) *
      ((2 * π * n) ^ (-(r : ℝ) / 2) * (cov (Q r)).det ^ (-(1 : ℝ) / 2)))) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have r0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have e1 : (2 * π * n) ^ (-(r : ℝ) / 2) * (2 * π * n) ^ (-(r : ℝ) / 2) = ((2 * π * n) ^ r)⁻¹ := by
    rw [← Real.rpow_add (by positivity), show -(r : ℝ) / 2 + -(r : ℝ) / 2 = -(r : ℝ) by ring, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  have e2 : (cov (A r)).det ^ (-(1 : ℝ) / 2) = ((r : ℝ) + 1) ^ (((r : ℝ) + 1) / 2) := by
    rw [det_A, one_div, ← Real.rpow_natCast, ← Real.rpow_neg r0.le, ← Real.rpow_mul r0.le]; congr 1; push_cast; ring
  have e3 : (cov (Q r)).det ^ (-(1 : ℝ) / 2) = 2 ^ r := by
    rw [det_Q, one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num),
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 1; ring
  rw [e2, e3]
  calc _ = lead r * (KK r ^ n * (((2 * π * n) ^ r)⁻¹ * (((r : ℝ) + 1) ^ (((r : ℝ) + 1) / 2) * 2 ^ r))) := by
        unfold leading lead KK; rw [mul_assoc 2 π, mul_pow 2 (π * n)]; field_simp
    _ = _ := by rw [← e1]; ring

/-- The first equivalent in (1), with a rate. -/
theorem size (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → Even n →
    |(#(ball r (center n)) : ℝ) / leading r n - 1| ≤ C / n := by
  obtain ⟨C, h⟩ := center_size hr
  obtain ⟨g₁, d₁, B₁, hB₁⟩ := both r (.inl rfl : A r = A r ∨ A r = Q r)
  obtain ⟨g₂, d₂, B₂, hB₂⟩ := both r (.inr rfl : Q r = A r ∨ Q r = Q r)
  obtain ⟨C₁, C10, h₁⟩ := g₁.first B₁ hB₁ d₁
  obtain ⟨C₂, C20, h₂⟩ := g₂.first B₂ hB₂ d₂
  refine ⟨|C| * (1 + C₁) * (1 + C₂) + C₁ * (1 + C₂) + C₂, by positivity, fun n hn ev => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have IA : 0 < In (A r) n := by
    obtain ⟨c, c0, l⟩ := (good_A r).lower; exact lt_of_lt_of_le (by positivity) (l n hn)
  have IQ : 0 < In (Q r) n := by
    obtain ⟨c, c0, l⟩ := (good_Q r).lower; exact lt_of_lt_of_le (by positivity) (l n hn)
  have K0 : 0 < KK r := by unfold KK; positivity
  have L0 := lead_pos r
  rw [leading_eq r n hn]
  have x := h n hn ev; have y := h₁ n hn; have z := h₂ n hn
  set g := (2 * π * n) ^ (-(r : ℝ) / 2) * (cov (A r)).det ^ (-(1 : ℝ) / 2)
  set g' := (2 * π * n) ^ (-(r : ℝ) / 2) * (cov (Q r)).det ^ (-(1 : ℝ) / 2)
  have g0 : 0 < g := by positivity
  have g0' : 0 < g' := by positivity
  set a := (#(ball r (center n)) : ℝ) / (lead r * (KK r ^ n * (In (A r) n * In (Q r) n))) with ha
  set b := In (A r) n / g with hb
  set c := In (Q r) n / g' with hc
  have e : (#(ball r (center n)) : ℝ) / (lead r * (KK r ^ n * (g * g'))) = a * b * c := by
    rw [ha, hb, hc]; field_simp
  have b0 : 0 ≤ b := by positivity
  have c0 : 0 ≤ c := by positivity
  have x' : |a - 1| ≤ |C| / n := x.trans (div_le_div_of_nonneg_right (le_abs_self _) n0.le)
  have b1 : b ≤ 1 + C₁ := by have := (abs_le.mp y).2; have := div_le_self C10 n1; linarith
  have c1 : c ≤ 1 + C₂ := by have := (abs_le.mp z).2; have := div_le_self C20 n1; linarith
  rw [e, show a * b * c - 1 = (a - 1) * b * c + (b - 1) * c + (c - 1) by ring]
  calc _ ≤ |(a - 1) * b * c| + |(b - 1) * c| + |c - 1| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ |C| / n * (1 + C₁) * (1 + C₂) + C₁ / n * (1 + C₂) + C₂ / n := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg c0]; gcongr
    _ = _ := by ring

end BallsLeaders
