module

public import Review.ExpansionSecondProof.Asym
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The constants and the table in the choice of the replacement law -/

noncomputable section
namespace FiniteMath.SecondTerm

/-- The exponent of the denominator bound. -/
def cost : ℝ := Real.log (4/3) + 1/10^11

theorem log_four_thirds_lt : Real.log (4/3) < 0.288 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.288 by norm_num) 4
  refine lt_of_lt_of_le ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_four_thirds_gt : 0.25 < Real.log (4/3) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h : Real.exp 0.25 ^ 4 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
  have h₁ := Real.exp_one_lt_d9
  by_contra! hc
  have : (4/3 : ℝ) ^ 4 ≤ Real.exp 0.25 ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
  rw [h] at this
  norm_num at this
  linarith

theorem cost_lt : cost < 0.2881 := by
  have := log_four_thirds_lt
  unfold cost
  linarith [show (1:ℝ)/10^11 < 0.0001 by norm_num]

theorem cost_pos : 0 < cost := by
  have := log_four_thirds_gt
  unfold cost
  positivity

/-- An upper bound for the exponential at a rational point. -/
theorem exp_div_le {k n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r) (h : (2.7182818286 : ℝ) ^ k ≤ r ^ n) :
    Real.exp (k / n) ≤ r := by
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h₁ : Real.exp (k / n) ^ n = Real.exp 1 ^ k := by
    rw [← Real.exp_natCast_mul, ← Real.exp_nat_mul]; congr 1; field_simp
  have h₂ : Real.exp 1 ^ k ≤ (2.7182818286 : ℝ) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le k
  exact le_of_pow_le_pow_left₀ hn hr (h₁.trans_le (h₂.trans h))

/-- The numerical requirements on one line of the table. -/
structure Row (p z lo hi : ℝ) : Prop where
  p_ge : 0.03 ≤ p
  p_le : p ≤ 0.09
  z_pos : 0 < z
  z_lt : z ≤ 0.81
  exponent : -(2 * Real.log (1 - 2*p)) ≤ z * 0.499
  entropy : p * Real.log p + (1-p) * Real.log (1-p) +
    1/10^4 * (Real.log (1-p) - Real.log p) ≤ -(hi + 0.001)
  gain : z ≤ 1/4 ∨ 0.2942 ≤ lo + (1-z)/3 * 0.693

theorem Row.make {p z lo hi : ℝ} (k n : ℕ) (hn : n ≠ 0) (h₁ : 0.03 ≤ p) (h₂ : p ≤ 0.09)
    (h₃ : 0 < z) (h₄ : z ≤ 0.81)
    (h₅ : 1 ≤ (1 - 2*p) * (1 + z*0.2495 + (z*0.2495)^2/2))
    (h₆ : (2.7182818286 : ℝ) ^ k ≤ (1/p) ^ n)
    (h₇ : hi + 0.0014 ≤ p * (k/n) + (1-p) * (p + p^2/2 - p^3/(1-p)))
    (h₈ : z ≤ 1/4 ∨ 0.2942 ≤ lo + (1-z)/3 * 0.693) : Row p z lo hi := by
  have hp : 0 < p := by linarith
  have hq : 0 < 1 - 2*p := by linarith
  refine ⟨h₁, h₂, h₃, h₄, ?_, ?_, h₈⟩
  · have e₁ := Real.quadratic_le_exp_of_nonneg (show 0 ≤ z*0.2495 by positivity)
    have e₂ : 1 ≤ (1 - 2*p) * Real.exp (z*0.2495) :=
      h₅.trans (mul_le_mul_of_nonneg_left e₁ hq.le)
    have e₃ : Real.exp (-(z*0.2495)) ≤ 1 - 2*p := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact e₂
    have e₄ := (Real.le_log_iff_exp_le hq).mpr e₃
    linarith
  · have e₁ : Real.log p ≤ -(k/n) := by
      have := exp_div_le hn (by positivity) h₆
      rw [Real.log_le_iff_le_exp hp, Real.exp_neg]
      rw [le_inv_comm₀ hp (Real.exp_pos _), ← one_div]
      exact this
    have e₂ : -4 ≤ Real.log p := by
      rw [Real.le_log_iff_exp_le hp]
      refine le_trans ?_ h₁
      have h : (Real.exp 1)⁻¹ ≤ 0.4 := by
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.exp_one_gt_d9
        norm_num at this ⊢
        linarith
      have e : Real.exp (-4) = (Real.exp 1)⁻¹ ^ 4 := by
        rw [← Real.exp_neg, ← Real.exp_natCast_mul]; norm_num
      rw [e]
      calc (Real.exp 1)⁻¹ ^ 4 ≤ 0.4 ^ 4 := pow_le_pow_left₀ (by positivity) h 4
        _ ≤ _ := by norm_num
    have e₃ : Real.log (1-p) ≤ -(p + p^2/2 - p^3/(1-p)) := by
      have h := Real.abs_log_sub_add_sum_range_le (x := p) (by rw [abs_of_pos hp]; linarith) 2
      rw [abs_of_pos hp] at h
      have h' := (abs_le.mp h).2
      norm_num [Finset.sum_range_succ] at h'
      linarith
    have e₄ : Real.log (1-p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have e₅ : p * Real.log p ≤ -(p * (k/n)) := by
      have := mul_le_mul_of_nonneg_left e₁ hp.le; linarith
    have e₆ : (1-p) * Real.log (1-p) ≤ -((1-p) * (p + p^2/2 - p^3/(1-p))) := by
      have := mul_le_mul_of_nonneg_left e₃ (show 0 ≤ 1-p by linarith); linarith
    have e₇ : 1/10^4 * (Real.log (1-p) - Real.log p) ≤ 0.0004 := by
      have : Real.log (1-p) - Real.log p ≤ 4 := by linarith
      calc _ ≤ (1/10^4 : ℝ) * 4 := mul_le_mul_of_nonneg_left this (by norm_num)
        _ = _ := by norm_num
    linarith

/-- The bit probabilities of the table. -/
def bits : Fin 8 → ℝ := ![0.03, 0.035, 0.04, 0.05, 0.06, 0.07, 0.08, 0.09]
/-- Upper bounds for the exponents. -/
def zeds : Fin 8 → ℝ := ![0.25, 0.295, 0.34, 0.43, 0.52, 0.615, 0.71, 0.81]
/-- The ends of the ranges of α. -/
def lows : Fin 8 → ℝ := ![0, 0.132, 0.148, 0.164, 0.194, 0.223, 0.248, 0.274]
def highs : Fin 8 → ℝ := ![0.132, 0.148, 0.164, 0.194, 0.223, 0.248, 0.274, 0.290]

theorem table (k : Fin 8) : Row (bits k) (zeds k) (lows k) (highs k) := by
  fin_cases k
  · exact Row.make 7 2 (by norm_num) (by norm_num [bits]) (by norm_num [bits]) (by norm_num [zeds])
      (by norm_num [zeds]) (by norm_num [bits, zeds]) (by norm_num [bits])
      (by norm_num [bits, highs]) (Or.inl (by norm_num [zeds]))
  · exact Row.make 10 3 (by norm_num) (by norm_num [bits]) (by norm_num [bits]) (by norm_num [zeds])
      (by norm_num [zeds]) (by norm_num [bits, zeds]) (by norm_num [bits])
      (by norm_num [bits, highs]) (Or.inr (by norm_num [zeds, lows]))
  · exact Row.make 16 5 (by norm_num) (by norm_num [bits]) (by norm_num [bits]) (by norm_num [zeds])
      (by norm_num [zeds]) (by norm_num [bits, zeds]) (by norm_num [bits])
      (by norm_num [bits, highs]) (Or.inr (by norm_num [zeds, lows]))
  · exact Row.make 59 20 (by norm_num) (by norm_num [bits]) (by norm_num [bits])
      (by norm_num [zeds])
      (by norm_num [zeds]) (by norm_num [bits, zeds]) (by norm_num [bits])
      (by norm_num [bits, highs]) (Or.inr (by norm_num [zeds, lows]))
  · exact Row.make 14 5 (by norm_num) (by norm_num [bits]) (by norm_num [bits]) (by norm_num [zeds])
      (by norm_num [zeds]) (by norm_num [bits, zeds]) (by norm_num [bits])
      (by norm_num [bits, highs]) (Or.inr (by norm_num [zeds, lows]))
  · exact Row.make 53 20 (by norm_num) (by norm_num [bits]) (by norm_num [bits])
      (by norm_num [zeds])
      (by norm_num [zeds]) (by norm_num [bits, zeds]) (by norm_num [bits])
      (by norm_num [bits, highs]) (Or.inr (by norm_num [zeds, lows]))
  · exact Row.make 5 2 (by norm_num) (by norm_num [bits]) (by norm_num [bits]) (by norm_num [zeds])
      (by norm_num [zeds]) (by norm_num [bits, zeds]) (by norm_num [bits])
      (by norm_num [bits, highs]) (Or.inr (by norm_num [zeds, lows]))
  · exact Row.make 12 5 (by norm_num) (by norm_num [bits]) (by norm_num [bits]) (by norm_num [zeds])
      (by norm_num [zeds]) (by norm_num [bits, zeds]) (by norm_num [bits])
      (by norm_num [bits, highs]) (Or.inr (by norm_num [zeds, lows]))

/-- The ranges cover all exponents up to the cost. -/
theorem table_covers {α : ℝ} (h : 0 ≤ α) (h' : α ≤ cost) : ∃ k, lows k ≤ α ∧ α ≤ highs k := by
  have hc := cost_lt
  by_cases h₁ : α ≤ 0.132
  · exact ⟨0, by simpa [lows] using h, by simpa [highs] using h₁⟩
  by_cases h₂ : α ≤ 0.148
  · exact ⟨1, by simpa [lows] using (not_le.mp h₁).le, by simpa [highs] using h₂⟩
  by_cases h₃ : α ≤ 0.164
  · exact ⟨2, by simpa [lows] using (not_le.mp h₂).le, by simpa [highs] using h₃⟩
  by_cases h₄ : α ≤ 0.194
  · exact ⟨3, by simpa [lows] using (not_le.mp h₃).le, by simpa [highs] using h₄⟩
  by_cases h₅ : α ≤ 0.223
  · exact ⟨4, by simpa [lows] using (not_le.mp h₄).le, by simpa [highs] using h₅⟩
  by_cases h₆ : α ≤ 0.248
  · exact ⟨5, by simpa [lows] using (not_le.mp h₅).le, by simpa [highs] using h₆⟩
  by_cases h₇ : α ≤ 0.274
  · exact ⟨6, by simpa [lows] using (not_le.mp h₆).le, by simpa [highs] using h₇⟩
  · exact ⟨7, by simpa [lows] using (not_le.mp h₇).le, by simp [highs]; linarith⟩

/-- The pointwise comparison at large frequencies. -/
theorem sharp_term {r U : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hU : 0 ≤ U)
    (h : U^2 ≤ 1 - (1 - 1/10^10) * r) :
    U * Real.exp (r^2/8 - 8/10^10 * r) ≤ 1 - (1/2 + 1/10^10) * r := by
  have hφ : 0 ≤ 1 - (1/2 + 1/10^10) * r := by nlinarith
  apply le_of_sq_le_sq _ hφ
  set x := r^2/8 - 8/10^10 * r with hx
  have e₁ : (1 - 2*x) * Real.exp (2*x) ≤ 1 := by
    have h₁ : 1 - 2*x ≤ Real.exp (-(2*x)) := by linarith [Real.add_one_le_exp (-(2*x))]
    calc _ ≤ Real.exp (-(2*x)) * Real.exp (2*x) :=
          mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have e₂ : U^2 ≤ (1 - (1/2 + 1/10^10) * r)^2 * (1 - 2*x) := by
    refine h.trans ?_
    have key : 0 ≤ r * (13/10^10 + r * (1/10^10 + 1/10^20 - 16/10^10 - 32/10^20) +
        r^2 * ((1 + 2/10^10)/4 + 16/10^10 * (1/2+1/10^10)^2) - r^3 * ((1/2+1/10^10)^2/4)) := by
      apply mul_nonneg hr
      have h₃ : r^3 ≤ r^2 := pow_le_pow_of_le_one hr hr' (by norm_num)
      rcases le_total r (3/4) with h₄ | h₄
      · nlinarith [sq_nonneg r]
      · have : (3/4)^2 ≤ r^2 := pow_le_pow_left₀ (by norm_num) h₄ 2
        norm_num at this ⊢
        nlinarith
    rw [hx]
    linear_combination key
  have e₃ : Real.exp x ^ 2 = Real.exp (2*x) := by rw [← Real.exp_natCast_mul]; norm_num
  rw [mul_pow, e₃]
  calc U^2 * Real.exp (2*x) ≤ (1 - (1/2 + 1/10^10) * r)^2 * (1 - 2*x) * Real.exp (2*x) :=
        mul_le_mul_of_nonneg_right e₂ (Real.exp_pos _).le
    _ = (1 - (1/2 + 1/10^10) * r)^2 * ((1 - 2*x) * Real.exp (2*x)) := by ring
    _ ≤ (1 - (1/2 + 1/10^10) * r)^2 * 1 := mul_le_mul_of_nonneg_left e₁ (sq_nonneg _)
    _ = _ := mul_one _

/-- The atom of the product law in the first case. -/
theorem sparse_atom {α : ℝ} (hα : α ≤ cost) (m : ℕ) :
    (3/4 - 5/10^11 : ℝ) ^ m ≤ Real.exp (-((α + 1/10^11) * m)) := by
  have h₁ : (3/4 - 5/10^11 : ℝ) ≤ Real.exp (-(cost + 1/10^11)) := by
    have e : -(cost + 1/10^11) = Real.log (3/4) + -(2/10^11) := by
      have : Real.log (3/4) = -Real.log (4/3) := by
        rw [← Real.log_inv]; norm_num
      rw [this, cost]; ring
    rw [e, Real.exp_add, Real.exp_log (by norm_num)]
    have := Real.add_one_le_exp (-(2/10^11) : ℝ)
    norm_num at this ⊢
    linarith
  calc (3/4 - 5/10^11 : ℝ) ^ m ≤ Real.exp (-(cost + 1/10^11)) ^ m :=
        pow_le_pow_left₀ (by norm_num) h₁ m
    _ = Real.exp (m * -(cost + 1/10^11)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have : (α + 1/10^11) * m ≤ (cost + 1/10^11) * m :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
      linarith

/-- The factor 1 − κ and the loss of the large frequencies cost at most 0.0012. -/
theorem gain_first {α : ℝ} (hα : 0 ≤ α) :
    Real.exp (0.293 - α) ≤ (1 - 1/10^5) * (0.999 * (2 - 4/10^5)) := by
  have h := exp_div_le (k := 1) (n := 3) (r := 1.4) (by norm_num) (by norm_num) (by norm_num)
  refine (Real.exp_le_exp.mpr (?_ : _ ≤ ((1:ℕ):ℝ)/((3:ℕ):ℝ))).trans (h.trans (by norm_num))
  norm_num
  linarith

theorem gain_second {α z lo : ℝ} (hα : lo ≤ α) (h : 0.2942 ≤ lo + (1-z)/3 * 0.693) :
    Real.exp (0.293 - α) ≤ (1 - 1/10^5) * (0.999 * Real.exp ((1-z)/3 * 0.693)) := by
  have h₁ : (1:ℝ) ≤ (1 - 1/10^5) * 0.999 * Real.exp 0.0012 := by
    have := Real.add_one_le_exp (0.0012 : ℝ)
    norm_num at this ⊢
    linarith
  calc Real.exp (0.293 - α) ≤ Real.exp ((1-z)/3 * 0.693 - 0.0012) :=
        Real.exp_le_exp.mpr (by linarith)
    _ ≤ (1 - 1/10^5) * 0.999 * Real.exp 0.0012 * Real.exp ((1-z)/3 * 0.693 - 0.0012) :=
        le_mul_of_one_le_left (Real.exp_pos _).le h₁
    _ = (1 - 1/10^5) * (0.999 * (Real.exp 0.0012 * Real.exp ((1-z)/3 * 0.693 - 0.0012))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 3; ring

theorem half_rpow_le {x : ℝ} (hx : 0 ≤ x) :
    (1/2 + 1/10^5 : ℝ) ^ x ≤ Real.exp (-(x * 0.693)) := by
  have h₁ : (1/2 + 1/10^5 : ℝ) ≤ Real.exp (-0.693) := by
    have e : (-0.693 : ℝ) = Real.log (1/2) + (Real.log 2 - 0.693) := by
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one]; ring
    rw [e, Real.exp_add, Real.exp_log (by norm_num)]
    have h₂ := Real.log_two_gt_d9
    have h₃ := Real.add_one_le_exp (Real.log 2 - 0.693)
    norm_num at h₂ h₃ ⊢
    linarith
  calc (1/2 + 1/10^5 : ℝ) ^ x ≤ Real.exp (-0.693) ^ x :=
        Real.rpow_le_rpow (by norm_num) h₁ hx
    _ = _ := by rw [← Real.exp_mul]; congr 1; ring

end FiniteMath.SecondTerm
end
