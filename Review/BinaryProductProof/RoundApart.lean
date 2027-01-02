module

public import Review.BinaryProductProof.RoundLogs

@[expose] public section

/-! # Separation from a tie by one integer witness

For sides up to `10^20` the two leading terms of the margin differ by a factor that is not
within `10^(-24)` or `2·10^(-22)` of one. -/

namespace SignProjection.Round

/-- If `w lA` is close to a multiple of `lC` and `w lB` is far from every multiple, then no
`g lC + lB - m lA` with small `m` is close to zero. -/
theorem apart {lA lB lC ε θ θ' : ℝ} {w a b : ℤ} (hw : 0 < w) (hC : 0 < lC)
    (h1 : |w * lA - a * lC| ≤ ε * lC) (h2 : θ * lC ≤ w * lB - b * lC)
    (h3 : w * lB - b * lC ≤ (1 - θ) * lC) {m : ℕ} (hm : m * ε ≤ θ - θ') (g : ℤ) :
    θ' * lC ≤ w * |g * lC + lB - m * lA| := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have e : (w : ℝ) * (g * lC + lB - m * lA) =
      ((w * g + b - (m : ℤ) * a : ℤ) : ℝ) * lC + (w * lB - b * lC) - m * (w * lA - a * lC) := by
    push_cast; ring
  have small : |(m : ℝ) * (w * lA - a * lC)| ≤ (θ - θ') * lC := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    calc (m : ℝ) * |w * lA - a * lC| ≤ m * (ε * lC) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
      _ = (m * ε) * lC := by ring
      _ ≤ (θ - θ') * lC := mul_le_mul_of_nonneg_right hm hC.le
  obtain ⟨s1, s2⟩ := abs_le.mp small
  rw [← abs_of_pos hw', ← abs_mul, e]
  rcases le_or_gt 0 (w * g + b - (m : ℤ) * a) with hk | hk
  · have : (0 : ℝ) ≤ ((w * g + b - (m : ℤ) * a : ℤ) : ℝ) * lC :=
      mul_nonneg (by exact_mod_cast hk) hC.le
    exact le_trans (by linarith) (le_abs_self _)
  · have k1 : ((w * g + b - (m : ℤ) * a : ℤ) : ℝ) ≤ -1 := by
      exact_mod_cast (show w * g + b - (m : ℤ) * a ≤ -1 by omega)
    have : ((w * g + b - (m : ℤ) * a : ℤ) : ℝ) * lC ≤ -1 * lC := mul_le_mul_of_nonneg_right k1 hC.le
    exact le_trans (by linarith) (neg_le_abs _)

/-- Two positive numbers differ by the factor `1 + δ` at least. -/
def Sep (P Q δ : ℝ) : Prop := P ≠ Q ∧ (Q < P → (1+δ) * Q ≤ P) ∧ (P < Q → (1+δ) * P ≤ Q)

theorem sep_of_log {P Q δ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hδ : 0 < δ)
    (h : δ ≤ |Real.log (P/Q)|) : Sep P Q δ := by
  refine ⟨?_, fun lt => ?_, fun lt => ?_⟩
  · rintro rfl
    rw [div_self hQ.ne', Real.log_one, abs_zero] at h
    linarith
  · have pos : 0 < Real.log (P/Q) := Real.log_pos ((one_lt_div hQ).mpr lt)
    rw [abs_of_pos pos] at h
    have := (Real.add_one_le_exp δ).trans (Real.exp_le_exp.mpr h)
    rw [Real.exp_log (div_pos hP hQ), le_div_iff₀ hQ] at this
    linarith
  · have neg : Real.log (P/Q) < 0 := Real.log_neg (div_pos hP hQ) ((div_lt_one hQ).mpr lt)
    rw [abs_of_neg neg, ← Real.log_inv, inv_div] at h
    have := (Real.add_one_le_exp δ).trans (Real.exp_le_exp.mpr h)
    rw [Real.exp_log (div_pos hQ hP), le_div_iff₀ hP] at this
    linarith

theorem sep_of_abs {P Q δ : ℝ} (_hP : 0 < P) (hQ : 0 < Q) (hδ : 0 ≤ δ) (h : δ < |P/Q - 1|) :
    Sep P Q δ := by
  refine ⟨?_, fun lt => ?_, fun lt => ?_⟩
  · rintro rfl
    rw [div_self hQ.ne', sub_self, abs_zero] at h
    linarith
  · have pos : 0 < P/Q - 1 := sub_pos.mpr ((one_lt_div hQ).mpr lt)
    rw [abs_of_pos pos, lt_sub_iff_add_lt, lt_div_iff₀ hQ] at h
    linarith
  · have neg : P/Q - 1 < 0 := sub_neg.mpr ((div_lt_one hQ).mpr lt)
    rw [abs_of_neg neg, neg_sub, lt_sub_comm, div_lt_iff₀ hQ] at h
    nlinarith [mul_nonneg hδ (sub_pos.mpr lt).le]

/-! ## Rank six -/

/-- The leading term of the population with seven types. -/
def P6 (m g : ℕ) : ℝ := 20 * 168^m * 24^g

/-- The leading term of the other population. -/
def Q6 (m g : ℕ) : ℝ := 6 * 170^m * 17^g

theorem P6_pos (m g : ℕ) : 0 < P6 m g := by unfold P6; positivity

theorem Q6_pos (m g : ℕ) : 0 < Q6 m g := by unfold Q6; positivity

theorem ratio6 (m g : ℕ) : P6 m g / Q6 m g = 10/3 * (84/85)^m * (24/17)^g := by
  have a : (168 : ℝ)^m = 2^m * 84^m := by rw [← mul_pow]; norm_num
  have b : (170 : ℝ)^m = 2^m * 85^m := by rw [← mul_pow]; norm_num
  rw [P6, Q6, a, b, div_pow, div_pow]
  field_simp
  ring

theorem log_ratio6 (m g : ℕ) : Real.log (P6 m g / Q6 m g) =
    g * Real.log (24/17) + Real.log (10/3) - m * Real.log (85/84) := by
  have e : (84 : ℝ)/85 = (85/84)⁻¹ := by norm_num
  rw [ratio6, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, e, Real.log_inv]
  ring

theorem apart6 {m : ℕ} (hm : m ≤ 10^20) (g : ℤ) :
    (1/10^24 : ℝ) ≤ |g * Real.log (24/17) + Real.log (10/3) - m * Real.log (85/84)| := by
  obtain ⟨a1, a2⟩ := logA6
  obtain ⟨b1, b2⟩ := logB6
  obtain ⟨c1, c2⟩ := logC6
  have hC : 0 < Real.log (24/17) := by linarith
  have hm' : (m : ℝ) ≤ 10^20 := by exact_mod_cast hm
  have key := apart (lA := Real.log (85/84)) (lB := Real.log (10/3)) (lC := Real.log (24/17))
    (ε := 2/10^22) (θ := 29/100) (θ' := 27/100) (w := 9124123008845976162137)
    (a := 313127523033601313438) (b := 31855876565148404924513) (by norm_num) hC
    (by rw [abs_le]; push_cast; constructor <;> linarith) (by push_cast; linarith)
    (by push_cast; linarith) (m := m) (by linarith) g
  push_cast at key
  linarith

theorem sep6 {m : ℕ} (hm : m ≤ 10^20) (g : ℕ) : Sep (P6 m g) (Q6 m g) (1/10^24) := by
  refine sep_of_log (P6_pos m g) (Q6_pos m g) (by norm_num) ?_
  rw [log_ratio6]
  exact_mod_cast apart6 hm g

/-! ## Rank seven -/

def P7 (m g : ℕ) : ℝ := 315 * 384^m * 48^g

def Q7 (m g : ℕ) : ℝ := 63 * 396^m * 33^g

theorem P7_pos (m g : ℕ) : 0 < P7 m g := by unfold P7; positivity

theorem Q7_pos (m g : ℕ) : 0 < Q7 m g := by unfold Q7; positivity

theorem ratio7 (m g : ℕ) : P7 m g / Q7 m g = 5 * (32/33)^m * (16/11)^g := by
  have a : (384 : ℝ)^m = 12^m * 32^m := by rw [← mul_pow]; norm_num
  have b : (396 : ℝ)^m = 12^m * 33^m := by rw [← mul_pow]; norm_num
  have c : (48 : ℝ)^g = 3^g * 16^g := by rw [← mul_pow]; norm_num
  have d : (33 : ℝ)^g = 3^g * 11^g := by rw [← mul_pow]; norm_num
  rw [P7, Q7, a, b, c, d, div_pow, div_pow]
  field_simp
  ring

theorem log_ratio7 (m g : ℕ) : Real.log (P7 m g / Q7 m g) =
    g * Real.log (16/11) + Real.log (5/1) - m * Real.log (33/32) := by
  have e : (32 : ℝ)/33 = (33/32)⁻¹ := by norm_num
  rw [ratio7, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, e, Real.log_inv, div_one]
  ring

theorem apart7 {m : ℕ} (hm : m ≤ 10^20) (g : ℤ) :
    (2/10^22 : ℝ) ≤ |g * Real.log (16/11) + Real.log (5/1) - m * Real.log (33/32)| := by
  obtain ⟨a1, a2⟩ := logA7
  obtain ⟨b1, b2⟩ := logB7
  obtain ⟨c1, c2⟩ := logC7
  have hC : 0 < Real.log (16/11) := by linarith
  have hm' : (m : ℝ) ≤ 10^20 := by exact_mod_cast hm
  have key := apart (lA := Real.log (33/32)) (lB := Real.log (5/1)) (lC := Real.log (16/11))
    (ε := 5/10^22) (θ := 36/100) (θ' := 31/100) (w := 560469449745968458334)
    (a := 46028492428776710071) (b := 2407410064219147471250) (by norm_num) hC
    (by rw [abs_le]; push_cast; constructor <;> linarith) (by push_cast; linarith)
    (by push_cast; linarith) (m := m) (by linarith) g
  push_cast at key
  linarith

theorem sep7 {m : ℕ} (hm : m ≤ 10^20) (g : ℕ) : Sep (P7 m g) (Q7 m g) (2/10^22) := by
  refine sep_of_log (P7_pos m g) (Q7_pos m g) (by norm_num) ?_
  rw [log_ratio7]
  exact_mod_cast apart7 hm g

/-! ## The witnesses as the paper states them -/

theorem witness_near {lA lC ε : ℝ} {w a : ℤ} (hC : 0 < lC) (h1 : w * lA - a * lC < ε * lC)
    (h2 : -(ε * lC) < w * lA - a * lC) : |w * (lA / lC) - a| < ε := by
  have e : w * (lA / lC) - a = (w * lA - a * lC) / lC := by field_simp
  rw [e, abs_div, abs_of_pos hC, div_lt_iff₀ hC, abs_lt]
  exact ⟨h2, h1⟩

theorem witness_far {lB lC θ : ℝ} {w b₀ : ℤ} (hC : 0 < lC) (h1 : θ * lC < w * lB - b₀ * lC)
    (h2 : w * lB - b₀ * lC < (1 - θ) * lC) (b : ℤ) : θ < |w * (lB / lC) - b| := by
  have e : w * (lB / lC) - b₀ = (w * lB - b₀ * lC) / lC := by field_simp
  have f1 : θ < w * (lB / lC) - b₀ := by rw [e, lt_div_iff₀ hC]; exact h1
  have f2 : w * (lB / lC) - b₀ < 1 - θ := by rw [e, div_lt_iff₀ hC]; exact h2
  rcases le_or_gt b b₀ with h | h
  · have : (b : ℝ) ≤ b₀ := by exact_mod_cast h
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have : (b₀ : ℝ) + 1 ≤ b := by exact_mod_cast (show b₀ + 1 ≤ b by omega)
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

theorem witnesses :
    (∃ a : ℤ, |9124123008845976162137 * (Real.log (85/84) / Real.log (24/17)) - a| < 2/10^22) ∧
    (∀ b : ℤ, 29/100 < |9124123008845976162137 * (Real.log (10/3) / Real.log (24/17)) - b|) ∧
    (∃ a : ℤ, |560469449745968458334 * (Real.log (33/32) / Real.log (16/11)) - a| < 5/10^22) ∧
    (∀ b : ℤ, 36/100 < |560469449745968458334 * (Real.log 5 / Real.log (16/11)) - b|) := by
  obtain ⟨a1, a2⟩ := logA6
  obtain ⟨b1, b2⟩ := logB6
  obtain ⟨c1, c2⟩ := logC6
  obtain ⟨a1', a2'⟩ := logA7
  obtain ⟨b1', b2'⟩ := logB7
  obtain ⟨c1', c2'⟩ := logC7
  rw [div_one] at b1' b2'
  have hC : 0 < Real.log (24/17) := by linarith
  have hC' : 0 < Real.log (16/11) := by linarith
  refine ⟨⟨313127523033601313438, ?_⟩, fun b => ?_, ⟨46028492428776710071, ?_⟩, fun b => ?_⟩
  · have := witness_near (lA := Real.log (85/84)) (lC := Real.log (24/17)) (w := 9124123008845976162137) (a := 313127523033601313438) (ε := 2/10^22) hC
      (by push_cast; linarith) (by push_cast; linarith)
    exact_mod_cast this
  · have := witness_far (lB := Real.log (10/3)) (lC := Real.log (24/17)) (w := 9124123008845976162137) (b₀ := 31855876565148404924513) (θ := 29/100) hC
      (by push_cast; linarith) (by push_cast; linarith) b
    exact_mod_cast this
  · have := witness_near (lA := Real.log (33/32)) (lC := Real.log (16/11)) (w := 560469449745968458334) (a := 46028492428776710071) (ε := 5/10^22) hC'
      (by push_cast; linarith) (by push_cast; linarith)
    exact_mod_cast this
  · have := witness_far (lB := Real.log 5) (lC := Real.log (16/11)) (w := 560469449745968458334) (b₀ := 2407410064219147471250) (θ := 36/100) hC'
      (by push_cast; linarith) (by push_cast; linarith) b
    exact_mod_cast this

end SignProjection.Round
