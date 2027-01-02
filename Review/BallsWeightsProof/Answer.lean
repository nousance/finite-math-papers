module

public import Review.BallsWeightsProof.Ratio

@[expose] public section

/-! Theorem 3.1 with real signs and exponentials. -/

noncomputable section
namespace BallsWeights
open Finset BallsBalance BallsSigns
open scoped Classical
open BallsRect (A Q P)

variable {r n : ℕ}

theorem to_int {σ : Fin n → ℝ} (h : Signs σ) : ∃ σ' : Fin n → ℤ, (∀ i, σ' i = 1 ∨ σ' i = -1) ∧ real σ' = σ := by
  refine ⟨fun i => if σ i = 1 then 1 else -1, fun i => by dsimp only; split_ifs <;> simp, funext fun i => ?_⟩
  unfold real
  rcases h i with e | e
  · simp [e]
  · have : ¬ ((-1 : ℝ) = 1) := by norm_num
    simp [e, this]

theorem answer (hr : 1 ≤ r) : (∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → Even n → ∀ X : Table n, Half X →
      ∀ σ τ : Fin n → ℝ, Minimizing X σ τ →
      |(#(ball r X) : ℝ) / #(ball r (center n)) - P r (errors X σ τ)| ≤
        C * Real.exp (-(c * matching (errors X σ τ))) / n) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → Even n → ∀ X : Table n, Half X →
      ∀ σ τ : Fin n → ℝ, Minimizing X σ τ →
      c * Real.exp (-(C * matching (errors X σ τ))) ≤ (#(ball r X) : ℝ) / #(ball r (center n)) ∧
      (#(ball r X) : ℝ) / #(ball r (center n)) ≤ C * Real.exp (-(c * matching (errors X σ τ))) := by
  obtain ⟨⟨C, s, s0, s1, C0, h⟩, a, a0, low⟩ := ratio hr
  set l := -Real.log s with hl
  have l0 : 0 < l := by have := Real.log_neg s0 s1; linarith
  have sp : ∀ m : ℕ, s ^ m = Real.exp (-(l * m)) := fun m => by
    conv_lhs => rw [show s = Real.exp (-l) by rw [hl, neg_neg, Real.exp_log s0]]
    rw [← Real.exp_nat_mul]; congr 1; ring
  have K1 : 1 < KK r := by
    unfold KK
    have h1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  set L := 32 * Real.log (KK r) with hL
  have L0 : 0 < L := by have := Real.log_pos K1; positivity
  have kp : ∀ m : ℕ, KK r ^ (32 * m) = Real.exp (L * m) := fun m => by
    conv_lhs => rw [← Real.exp_log (by linarith : 0 < KK r)]
    rw [← Real.exp_nat_mul]; congr 1; rw [hL]; push_cast; ring
  refine ⟨⟨C, l, l0, fun n hn ev X hX σ τ mn => ?_⟩, min a l, max L (1 + C), lt_min a0 l0, lt_max_of_lt_left L0,
    fun n hn ev X hX σ τ mn => ?_⟩
  · obtain ⟨σ', h1, rfl⟩ := to_int mn.1
    obtain ⟨τ', h2, rfl⟩ := to_int mn.2.1
    rw [← sp]; exact (h n hn ev X hX σ' τ' h1 h2 mn).1
  · obtain ⟨σ', h1, rfl⟩ := to_int mn.1
    obtain ⟨τ', h2, rfl⟩ := to_int mn.2.1
    have u := (h n hn ev X hX σ' τ' h1 h2 mn).2
    have w := low n hn ev X hX σ' τ' h1 h2 mn
    set m := matching (errors X (real σ') (real τ'))
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [kp] at w; rw [sp] at u
    constructor
    · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      refine (min_le_left a l).trans (w.trans ?_)
      have q0 : 0 ≤ (#(ball r X) : ℝ) / #(ball r (center n)) := by positivity
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) m0)) q0
    · refine u.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        (le_trans L0.le (le_max_left _ _)))
      exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) m0)

/-- The first equivalent in (1). -/
theorem center_size (hr : 1 ≤ r) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → Even n →
    |(#(ball r (center n)) : ℝ) / (lead r * (KK r ^ n * (In (A r) n * In (Q r) n))) - 1| ≤ C / n := by
  obtain ⟨C, s, C0, s0, s1, sc⟩ := scale hr
  refine ⟨C, fun n hn ev => ?_⟩
  have L0 := lead_pos r
  have IA : 0 < In (A r) n := by
    obtain ⟨c, c0, l⟩ := (good_A r).lower; exact lt_of_lt_of_le (by positivity) (l n hn)
  have IQ : 0 < In (Q r) n := by
    obtain ⟨c, c0, l⟩ := (good_Q r).lower; exact lt_of_lt_of_le (by positivity) (l n hn)
  have K0 : 0 < KK r := by unfold KK; positivity
  have h := (sc n hn (center n) (center_half ev) _ _ (center_signs n).1 (center_signs n).2 (center_min n)).1
  rw [center_errors, P_empty, matching_empty, pow_zero, mul_one, mul_one] at h
  set G := lead r * (KK r ^ n * (In (A r) n * In (Q r) n))
  have G0 : 0 < G := by positivity
  rw [div_sub_one G0.ne', abs_div, abs_of_pos G0, div_le_iff₀ G0]
  exact h.trans (le_of_eq (by ring))

end BallsWeights
