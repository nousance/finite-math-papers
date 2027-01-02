module

public import Review.BallsPackProof.Scales

@[expose] public section

/-! The converse: the numbers. -/

noncomputable section
namespace BallsPack
open Finset Filter Topology
open BallsRows (level rate)

/-- The function tau x + c e^(-x) has the minimum tau (1 + log(c / tau)). -/
lemma least_cost {c t : ℝ} (c0 : 0 < c) (t0 : 0 < t) (y : ℝ) : t * (1 + Real.log (c / t)) ≤ t * y + c * Real.exp (-y) := by
  have e : c * Real.exp (-y) = t * Real.exp (Real.log (c / t) - y) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]; field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log (c / t) - y)) t0.le
  linarith

lemma middle_cost {c t θ ε M y : ℝ} {m : ℕ} (c0 : 0 < c) (t0 : 0 < t) (th0 : 0 < θ) (th1 : θ ≤ 1 / 4) (m1 : 1 ≤ m) (m2 : m ≤ 2) (hy : -M ≤ y) (hθ : 5 * θ * c * Real.exp M ≤ ε) :
    t * (1 + Real.log (m * c / t)) - ε ≤ (m - θ) * ((1 - θ) * (c * Real.exp (-(y + θ)))) + t * y := by
  have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℝ) ≤ 2 := by exact_mod_cast m2
  have L := least_cost (c := m * c) (by positivity) t0 y
  have e1 : 1 - θ ≤ Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
  have e0 := Real.exp_pos (-y)
  have e2 : Real.exp (-y) ≤ Real.exp M := Real.exp_le_exp.2 (by linarith)
  have e3 : Real.exp (-(y + θ)) = Real.exp (-θ) * Real.exp (-y) := by rw [← Real.exp_add]; congr 1; ring
  have k : (m : ℝ) - 5 * θ ≤ (m - θ) * (1 - θ) * (1 - θ) := by
    nlinarith [mul_nonneg th0.le (sub_nonneg.2 m2'), sq_nonneg θ, mul_nonneg (mul_nonneg th0.le th0.le) (show 0 ≤ (m : ℝ) - θ by linarith)]
  have k2 : ((m : ℝ) - 5 * θ) * (c * Real.exp (-y)) ≤ (m - θ) * ((1 - θ) * (c * Real.exp (-(y + θ)))) := by
    rw [e3]
    calc _ ≤ (m - θ) * (1 - θ) * (1 - θ) * (c * Real.exp (-y)) := by gcongr
      _ ≤ (m - θ) * (1 - θ) * Real.exp (-θ) * (c * Real.exp (-y)) := by
          have : 0 ≤ ((m : ℝ) - θ) * (1 - θ) := mul_nonneg (by linarith) (by linarith)
          gcongr
      _ = _ := by ring
  have k3 : 5 * θ * c * Real.exp (-y) ≤ ε := (by gcongr : 5 * θ * c * Real.exp (-y) ≤ 5 * θ * c * Real.exp M).trans hθ
  nlinarith

/-- The threshold M beyond which the exponential part of the cost dominates. -/
lemma far (h : ℕ) {t₁ : ℝ} (t1 : 0 ≤ t₁) (V : ℝ) : ∃ M : ℕ, 1 ≤ M ∧ V ≤ M ∧ ∀ y : ℝ, (M : ℝ) ≤ y → t₁ * (y + 1) + t₁ * V ≤ 1 / 2 * c1 h * Real.exp y := by
  have c := c1_pos h
  have l : Tendsto (fun y : ℝ => Real.exp y / y ^ 1) atTop atTop := Real.tendsto_exp_div_pow_atTop 1
  obtain ⟨M₀, H⟩ := eventually_atTop.1 (l.eventually_ge_atTop ((t₁ * (2 + |V|)) / (1 / 2 * c1 h)))
  obtain ⟨M, hM⟩ := exists_nat_ge (max M₀ (max V 1))
  have m1 : M₀ ≤ M := (le_max_left _ _).trans hM
  have m2 : V ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have m3 : (1 : ℝ) ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  refine ⟨M, by exact_mod_cast m3, m2, fun y hy => ?_⟩
  have y1 : 1 ≤ y := m3.trans hy
  have := H y (m1.trans hy)
  rw [pow_one, div_le_div_iff₀ (by positivity) (by linarith)] at this
  have a : t₁ * V ≤ t₁ * |V| := by gcongr; exact le_abs_self V
  have b : t₁ * |V| ≤ t₁ * |V| * y := le_mul_of_one_le_right (by positivity) y1
  have c' : t₁ ≤ t₁ * y := le_mul_of_one_le_right t1 y1
  nlinarith

/-- The far end: the tests at -ceil(2 log log n) cost more than all the rest. -/
lemma end_cost {h : ℕ} (hh : 1 ≤ h) (t₁ V C : ℝ) : ∀ᶠ n : ℕ in atTop, 1 ≤ b0 h n ∧
    t₁ * (√n * u0 h n) + t₁ * V * b0 h n + C ≤ 1 / 2 * c1 h * b0 h n * Real.log n ^ 2 := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have c := c1_pos h
  filter_upwards [logs hh (C := 1) zero_le_one one_pos, log_top.eventually_ge_atTop (max 1 ((|t₁| * (2 * h - 1) + |t₁ * V| + |C|) / (1 / 2 * c1 h))), eventually_ge_atTop 1, (u0_top hh).eventually_ge_atTop 1] with n hl l n1 u1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have l1 : 1 ≤ Real.log n := (le_max_left _ _).trans l
  have l2 := (le_max_right _ _).trans l
  rw [div_le_iff₀ (by positivity)] at l2
  have b1 : 1 ≤ b0 h n := by linarith [hl.2]
  refine ⟨b1, ?_⟩
  have e : √n * u0 h n = b0 h n * ((2 * h - 1) * Real.log n) := by
    have : u0 h n * u0 h n = (2 * h - 1) * Real.log n := Real.mul_self_sqrt (mul_nonneg (by linarith) (by linarith))
    unfold b0; rw [← this]; field_simp
  rw [e]
  have k0 : 0 ≤ (2 * h - 1 : ℝ) := by linarith
  have a1 : t₁ * (b0 h n * ((2 * h - 1) * Real.log n)) ≤ b0 h n * (|t₁| * (2 * h - 1) * Real.log n) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self t₁) (show 0 ≤ b0 h n * ((2 * h - 1) * Real.log n) by positivity)
    linarith
  have a2 : t₁ * V * b0 h n ≤ b0 h n * (|t₁ * V| * Real.log n) := by
    calc _ ≤ |t₁ * V| * b0 h n := by gcongr; exact le_abs_self _
      _ ≤ |t₁ * V| * b0 h n * Real.log n := le_mul_of_one_le_right (by positivity) l1
      _ = _ := by ring
  have a3 : C ≤ b0 h n * (|C| * Real.log n) := by
    calc C ≤ |C| * 1 := by rw [mul_one]; exact le_abs_self C
      _ ≤ |C| * (b0 h n * Real.log n) := by gcongr; nlinarith
      _ = _ := by ring
  have a4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l2 (show 0 ≤ Real.log n by linarith)) (show 0 ≤ b0 h n by linarith)
  nlinarith

end BallsPack
