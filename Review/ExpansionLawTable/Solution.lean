module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# The table of bit laws

The table "Choice of bit law" of The second term in the singularity probability of a random sign
matrix, and the numerical claims after it.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionLawTable

/-- The number z for a bit law of mean p, with b = 0.499. -/
def exponent (p : ℝ) : ℝ := -(2 * Real.log (1 - 2*p)) / 0.499

/-- The entropy H(p). -/
def entropy (p : ℝ) : ℝ := -(p * Real.log p) - (1-p) * Real.log (1-p)

/-- The logarithm of the gain G on the applicable line of the lemma on the ball. -/
def logGain (z : ℝ) : ℝ := if z ≤ 1/4 then Real.log 2 else (1-z)/3 * Real.log 2

/-- One line of the table: the range [lo, hi] of α, the mean p, and the bounds of the last
three columns. -/
def Line (lo hi p z H g : ℝ) : Prop :=
  0 < exponent p ∧ exponent p < z ∧ H < entropy p ∧ ∀ α, lo ≤ α → α ≤ hi → g < α + logGain (exponent p)

theorem exp_five {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y^2/2 + y^3/6 + y^4/24 + y^5/120 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem exponent_lt {p z : ℝ} (hp : 0 < 1 - 2*p) (hz : 0 ≤ z) (h : 1 < (1 - 2*p) *
    (1 + z*0.2495 + (z*0.2495)^2/2 + (z*0.2495)^3/6 + (z*0.2495)^4/24 + (z*0.2495)^5/120)) :
    exponent p < z := by
  have h₁ := exp_five (show 0 ≤ z*0.2495 by positivity)
  have h₂ : 1 < (1 - 2*p) * Real.exp (z*0.2495) := h.trans_le (mul_le_mul_of_nonneg_left h₁ hp.le)
  have h₃ : Real.exp (-(z*0.2495)) < 1 - 2*p := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    exact h₂
  have h₄ := (Real.lt_log_iff_exp_lt hp).mpr h₃
  unfold exponent
  rw [div_lt_iff₀ (by norm_num)]
  linarith

theorem exponent_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) : 0 < exponent p := by
  unfold exponent
  have := Real.log_neg (show 0 < 1 - 2*p by linarith) (by linarith)
  apply div_pos <;> linarith

theorem exp_ratio_le {k n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (h : (2.7182818286 : ℝ) ^ k ≤ r ^ n) : Real.exp (k / n) ≤ r := by
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h₁ : Real.exp (k / n) ^ n = Real.exp 1 ^ k := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; field_simp
  have h₂ : Real.exp 1 ^ k ≤ (2.7182818286 : ℝ) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le k
  exact le_of_pow_le_pow_left₀ hn hr (h₁.trans_le (h₂.trans h))

theorem entropy_gt {p H : ℝ} (k n : ℕ) (hn : n ≠ 0) (hp : 0 < p) (hp' : p < 1/2)
    (h : (2.7182818286 : ℝ) ^ k ≤ (1/p) ^ n)
    (hH : H < p * (k/n) + (1-p) * (p + p^2/2 + p^3/3 - p^4/(1-p))) : H < entropy p := by
  have e₁ : Real.log p ≤ -(k/n) := by
    have := exp_ratio_le hn (by positivity) h
    rw [Real.log_le_iff_le_exp hp, Real.exp_neg]
    rw [le_inv_comm₀ hp (Real.exp_pos _), ← one_div]
    exact this
  have e₃ : Real.log (1-p) ≤ -(p + p^2/2 + p^3/3 - p^4/(1-p)) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := p) (by rw [abs_of_pos hp]; linarith) 3
    rw [abs_of_pos hp] at h
    have h' := (abs_le.mp h).2
    norm_num [Finset.sum_range_succ] at h'
    linarith
  have e₅ := mul_le_mul_of_nonneg_left e₁ hp.le
  have e₆ := mul_le_mul_of_nonneg_left e₃ (show 0 ≤ 1-p by linarith)
  unfold entropy
  linarith

theorem line_of {lo hi p z H g : ℝ} (hp : 0 < p) (hp' : p < 1/2) (h₁ : exponent p < z)
    (h₂ : H < entropy p) (h₃ : z ≤ 1/4 ∧ g < lo + 0.6931471803 ∨
      z ≤ 1 ∧ g < lo + (1-z)/3 * 0.6931471803) : Line lo hi p z H g := by
  refine ⟨exponent_pos hp hp', h₁, h₂, fun α hα _ => ?_⟩
  have hl := Real.log_two_gt_d9
  rcases h₃ with ⟨hz, hg⟩ | ⟨hz, hg⟩
  · unfold logGain
    rw [if_pos (h₁.le.trans hz)]
    linarith
  · have h₄ : (1-z)/3 * 0.6931471803 ≤ logGain (exponent p) := by
      unfold logGain
      have hz₀ := exponent_pos hp hp'
      have h₅ : (1-z)/3 * 0.6931471803 ≤ (1-z)/3 * Real.log 2 :=
        mul_le_mul_of_nonneg_left hl.le (by linarith)
      split
      · nlinarith
      · refine h₅.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    linarith

theorem table :
    Line 0 0.132 0.030 0.249 0.134 0.693 ∧ Line 0.132 0.148 0.035 0.291 0.151 0.295 ∧
    Line 0.148 0.164 0.040 0.335 0.167 0.301 ∧ Line 0.164 0.194 0.050 0.423 0.198 0.297 ∧
    Line 0.194 0.223 0.060 0.513 0.226 0.306 ∧ Line 0.223 0.248 0.070 0.605 0.253 0.314 ∧
    Line 0.248 0.274 0.080 0.699 0.278 0.317 ∧ Line 0.274 0.290 0.090 0.796 0.302 0.321 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact line_of (by norm_num) (by norm_num) (exponent_lt (by norm_num) (by norm_num) (by norm_num))
      (entropy_gt 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Or.inl (by norm_num))
  · exact line_of (by norm_num) (by norm_num) (exponent_lt (by norm_num) (by norm_num) (by norm_num))
      (entropy_gt 67 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Or.inr (by norm_num))
  · exact line_of (by norm_num) (by norm_num) (exponent_lt (by norm_num) (by norm_num) (by norm_num))
      (entropy_gt 16 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Or.inr (by norm_num))
  · exact line_of (by norm_num) (by norm_num) (exponent_lt (by norm_num) (by norm_num) (by norm_num))
      (entropy_gt 239 80 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Or.inr (by norm_num))
  · exact line_of (by norm_num) (by norm_num) (exponent_lt (by norm_num) (by norm_num) (by norm_num))
      (entropy_gt 14 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Or.inr (by norm_num))
  · exact line_of (by norm_num) (by norm_num) (exponent_lt (by norm_num) (by norm_num) (by norm_num))
      (entropy_gt 109 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Or.inr (by norm_num))
  · exact line_of (by norm_num) (by norm_num) (exponent_lt (by norm_num) (by norm_num) (by norm_num))
      (entropy_gt 63 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Or.inr (by norm_num))
  · exact line_of (by norm_num) (by norm_num) (exponent_lt (by norm_num) (by norm_num) (by norm_num))
      (entropy_gt 65 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (Or.inr (by norm_num))

/-- The ranges cover all α up to C = log(4/3) + 10⁻¹¹. -/
theorem range_end : Real.log (4/3) + 1/10^11 < 0.290 := by
  have h : Real.log (4/3) < 0.2885 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := exp_five (show (0:ℝ) ≤ 0.2885 by norm_num)
    refine lt_of_lt_of_le ?_ this
    norm_num
  linarith

/-- The correction for the conditioning. -/
theorem correction (p : ℝ) (h : 0.03 ≤ p) (h' : p ≤ 0.09) :
    1/10^4 * |Real.log ((1-p)/p)| < 0.0004 := by
  have hp : 0 < p := by linarith
  have h₁ : 1 < (1-p)/p := by rw [lt_div_iff₀ hp]; linarith
  have h₂ : (1-p)/p < Real.exp 4 := by
    have h₃ : (1-p)/p ≤ 0.97/0.03 := div_le_div₀ (by norm_num) (by linarith) (by norm_num) h
    have h₄ := Real.exp_one_gt_d9
    have h₅ : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    have h₆ : (2.7:ℝ)^4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [h₅]
    refine lt_of_le_of_lt h₃ (lt_of_lt_of_le ?_ h₆)
    norm_num
  have h₃ := (Real.log_lt_iff_lt_exp (by linarith)).mpr h₂
  rw [abs_of_pos (Real.log_pos h₁)]
  linarith

/-- The factor lost in the congruence bound. -/
theorem factor : Real.exp 0.293 < 0.999 * Real.exp 0.295 := by
  have h : Real.exp 0.295 = Real.exp 0.293 * Real.exp 0.002 := by rw [← Real.exp_add]; norm_num
  have h₁ := Real.add_one_le_exp (0.002:ℝ)
  have h₂ := Real.exp_pos (0.293:ℝ)
  rw [h]
  nlinarith

end FiniteMath.Verification.ExpansionLawTable
end
