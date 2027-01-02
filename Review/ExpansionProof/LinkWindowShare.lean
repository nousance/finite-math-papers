module

public import Review.ExpansionProof.LinkWindow

@[expose] public section

/-! # The limiting shares of the two square deficiency-two mechanisms -/

noncomputable section
namespace FiniteMath.Boundary.Links

/-- The value of q = exp(−y) at which the two contributions agree. -/
def criticalQ (t : ℝ) : ℝ :=
  (Real.exp (12*t) + 3 * Real.exp (-4*t)) / (3 * Real.cosh (4*t)^2)

theorem tripleLimit_pos (y t : ℝ) : 0 < tripleLimit y t := by
  unfold tripleLimit
  positivity

theorem pairsLimit_pos (y t : ℝ) : 0 < pairsLimit y t :=
  mul_pos (pow_pos (Real.exp_pos _) _) (pow_pos (Real.cosh_pos _) _)

theorem criticalQ_pos (t : ℝ) : 0 < criticalQ t := by
  apply div_pos
  · positivity
  · exact mul_pos (by norm_num) (pow_pos (Real.cosh_pos _) _)

theorem window_sum_pos (y t : ℝ) : 0 < tripleLimit y t + pairsLimit y t :=
  add_pos (tripleLimit_pos y t) (pairsLimit_pos y t)

private theorem factor_limits (y t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ tripleLimit y t = C * criticalQ t ∧
      pairsLimit y t = C * Real.exp (-y) := by
  have hc := Real.cosh_pos (4*t)
  refine ⟨Real.exp (-y)^3 * Real.cosh (4*t)^2, by positivity, ?_, ?_⟩
  · unfold tripleLimit criticalQ
    field_simp
  · unfold pairsLimit
    ring

/-- The factor shared by the two limits cancels before conditioning. -/
theorem triple_share (y t : ℝ) :
    tripleLimit y t / (tripleLimit y t + pairsLimit y t) =
      criticalQ t / (Real.exp (-y) + criticalQ t) := by
  obtain ⟨C, hc, h₁, h₂⟩ := factor_limits y t
  rw [h₁, h₂, ← mul_add, mul_div_mul_left _ _ hc.ne', add_comm]

theorem pairs_share (y t : ℝ) :
    pairsLimit y t / (tripleLimit y t + pairsLimit y t) =
      Real.exp (-y) / (Real.exp (-y) + criticalQ t) := by
  obtain ⟨C, hc, h₁, h₂⟩ := factor_limits y t
  rw [h₁, h₂, ← mul_add, mul_div_mul_left _ _ hc.ne', add_comm]

theorem shares_complementary (y t : ℝ) :
    pairsLimit y t / (tripleLimit y t + pairsLimit y t) =
      1 - tripleLimit y t / (tripleLimit y t + pairsLimit y t) := by
  rw [one_sub_div (window_sum_pos y t).ne', add_sub_cancel_left]

theorem share_tie_iff (y t : ℝ) :
    tripleLimit y t / (tripleLimit y t + pairsLimit y t) = 1/2 ↔
      Real.exp (-y) = criticalQ t := by
  have h := add_pos (Real.exp_pos (-y)) (criticalQ_pos t)
  rw [triple_share, div_eq_div_iff h.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  constructor <;> intro he <;> linarith

theorem triple_majority_iff (y t : ℝ) :
    1/2 < tripleLimit y t / (tripleLimit y t + pairsLimit y t) ↔
      Real.exp (-y) < criticalQ t := by
  have h := add_pos (Real.exp_pos (-y)) (criticalQ_pos t)
  rw [triple_share, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) h]
  constructor <;> intro he <;> linarith

theorem criticalQ_zero : criticalQ 0 = 4/3 := by
  norm_num [criticalQ]

theorem tripleLimit_zero_bias (y : ℝ) :
    tripleLimit y 0 = 4 * Real.exp (-y)^3 / 3 := by
  norm_num [tripleLimit]
  ring

theorem pairsLimit_zero_bias (y : ℝ) :
    pairsLimit y 0 = Real.exp (-y)^4 := by
  simp [pairsLimit]

theorem triple_share_zero :
    tripleLimit 0 0 / (tripleLimit 0 0 + pairsLimit 0 0) = 4/7 := by
  rw [triple_share, criticalQ_zero]
  norm_num

theorem pairs_share_zero :
    pairsLimit 0 0 / (tripleLimit 0 0 + pairsLimit 0 0) = 3/7 := by
  rw [pairs_share, criticalQ_zero]
  norm_num

/-- With unbiased signs the crossover is at q = 4/3. -/
theorem share_tie_zero :
    let y := -Real.log (4/3)
    tripleLimit y 0 / (tripleLimit y 0 + pairsLimit y 0) = 1/2 ∧
      pairsLimit y 0 / (tripleLimit y 0 + pairsLimit y 0) = 1/2 := by
  intro y
  have hq : Real.exp (-y) = criticalQ 0 := by
    rw [criticalQ_zero, show y = _ from rfl, neg_neg, Real.exp_log (by norm_num)]
  have h := (share_tie_iff y 0).mpr hq
  exact ⟨h, by rw [shares_complementary, h]; norm_num⟩

end FiniteMath.Boundary.Links
end
