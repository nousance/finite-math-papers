module

public import Review.BallsPackProof.Rates
public import Review.BallsPackProof.Sets

@[expose] public section

/-! The predicted cost, and the final comparison for the construction. -/

noncomputable section
namespace BallsPack
open Finset Filter Topology
open BallsRows (level rate tables)
open scoped Classical

abbrev tau (h : ℕ) (p : ℝ) : ℝ := BallsNormal.tau h p (flog h)

/-- n mu + tau sqrt(n) u₀ + tau b₀ (1 + log(c_m / tau)) with c_m = m c₁. -/
def price (m h n : ℕ) (p : ℝ) : ℝ :=
  n * BallsFill.mean h p + tau h p * (√n * u0 h n) + tau h p * b0 h n * (1 + Real.log (m * c1 h / tau h p))

lemma lvl (h n : ℕ) (x : ℝ) : √n * level h n x = √n * u0 h n + b0 h n * x := by
  unfold level b0 u0; ring

lemma logs {h : ℕ} (hh : 1 ≤ h) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, 0 < b0 h n ∧ C * (1 + Real.log n) ≤ ε * b0 h n := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  filter_upwards [BallsTilt.ev_log (C * 4 * h / ε) 2 (s := 1 / 2) (by norm_num), log_top.eventually_ge_atTop 1, eventually_ge_atTop 1, (u0_top hh).eventually_ge_atTop 1] with n hl l1 n1 u1
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have s0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 n0
  have u : u0 h n ≤ 2 * h * Real.log n := by
    unfold u0
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left l1 (show 0 ≤ (h : ℝ) * h * Real.log n by positivity), mul_le_mul_of_nonneg_right h1 (show 0 ≤ (h : ℝ) * Real.log n by positivity)]
  refine ⟨div_pos s0 (by linarith), ?_⟩
  unfold b0
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  rw [← Real.sqrt_eq_rpow, div_mul_eq_mul_div, div_le_iff₀ hε] at hl
  calc _ ≤ C * (Real.log n + Real.log n) * (2 * h * Real.log n) := by gcongr
    _ = C * 4 * h * Real.log n ^ 2 := by ring
    _ ≤ _ := by linarith

/-- Uniform bounds for tau. -/
lemma tau_bounds {η : ℝ} (hη : 0 < η) {h : ℕ} (h2 : 2 ≤ h) : ∃ t₀ t₁ : ℝ, 0 < t₀ ∧ t₀ ≤ t₁ ∧ ∀ p : ℝ, η ≤ p → p ≤ 1 - η → t₀ ≤ tau h p ∧ tau h p ≤ t₁ := by
  obtain ⟨c, c0, H⟩ := BallsTypical.tau_ge hη (BallsTypical.nonaffine_log h2)
  refine ⟨c, max c (BallsTypical.tauMax h (flog h)), c0, le_max_left _ _, fun p p0 p1 => ⟨H p p0 p1, le_max_of_le_right ?_⟩⟩
  exact BallsTypical.tau_le (by linarith) (by linarith) (by omega) _

/-- The minimizer x = log(c_m / tau) stays bounded. -/
lemma best_bounded {t₀ t₁ : ℝ} (h0 : 0 < t₀) (h : ℕ) : ∃ x₁ : ℝ, 0 ≤ x₁ ∧ ∀ (m : ℕ) (t : ℝ), 1 ≤ m → m ≤ 2 → t₀ ≤ t → t ≤ t₁ → |Real.log (m * c1 h / t)| ≤ x₁ := by
  have c := c1_pos h
  refine ⟨|Real.log (c1 h / t₁)| + |Real.log (2 * c1 h / t₀)|, by positivity, fun m t m1 m2 a b => ?_⟩
  have t0 : 0 < t := by linarith
  have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℝ) ≤ 2 := by exact_mod_cast m2
  have l1 : Real.log (c1 h / t₁) ≤ Real.log (m * c1 h / t) := by
    refine Real.log_le_log (div_pos c (by linarith)) ?_
    gcongr; nlinarith
  have l2 : Real.log (m * c1 h / t) ≤ Real.log (2 * c1 h / t₀) := by
    refine Real.log_le_log (by positivity) ?_
    gcongr
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (c1 h / t₁)), abs_nonneg (Real.log (2 * c1 h / t₀))]
  · linarith [le_abs_self (Real.log (2 * c1 h / t₀)), abs_nonneg (Real.log (c1 h / t₁))]

lemma p_range {η : ℝ} {n d : ℕ} (n0 : 0 < n) (h1 : η * n ≤ d) (h2 : d ≤ (1 - η) * n) : η ≤ (d : ℝ) / n ∧ (d : ℝ) / n ≤ 1 - η := by
  have : (0 : ℝ) < n := by exact_mod_cast n0
  exact ⟨by rwa [le_div_iff₀ this], by rwa [div_le_iff₀ this]⟩

/-- The cost of the construction at x = log(c_m / tau). -/
theorem cost_up {η : ℝ} (hη : 0 < η) {h : ℕ} (h2 : 2 ≤ h) {ε : ℝ} (hε : 0 < ε) : ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ n : ℕ in atTop, ∀ (m d : ℕ) (A x : ℝ), 1 ≤ m → m ≤ 2 → η * n ≤ d → d ≤ (1 - η) * n →
    x = Real.log (m * c1 h / tau h (d / n)) →
    1 / 2 * Real.exp (-((m + θ) * rate h n x)) ≤ A * (3 * (n : ℝ) ^ h * Real.exp (n * BallsFill.mean h (d / n) + tau h (d / n) * (√n * level h n x))) →
      0 < A ∧ -Real.log A ≤ price m h n (d / n) + ε * b0 h n := by
  have hh : 1 ≤ h := by omega
  obtain ⟨t₀, t₁, t00, t01, T⟩ := tau_bounds hη h2
  obtain ⟨x₁, x0, X⟩ := best_bounded (t₀ := t₀) (t₁ := t₁) t00 h
  have t10 : 0 < t₁ := by linarith
  obtain ⟨θ, th0, th1, th2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 6 * t₁ * θ ≤ ε := by
    refine ⟨min 1 (ε / (6 * t₁)), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right 1 (ε / (6 * t₁)); rwa [le_div_iff₀' (by positivity)] at this
  refine ⟨θ, th0, ?_⟩
  filter_upwards [logs hh (C := 6 + h) (by positivity) (half_pos hε), rate_asymp hh x₁ th0, eventually_ge_atTop 1, log_top.eventually_ge_atTop 0, (Real.tendsto_log_atTop.comp log_top).eventually_ge_atTop x₁] with
    n hl hr n1 l0 ll m d A x m1 m2 d1 d2 hx H
  simp only [Function.comp] at ll
  obtain ⟨b1, hl⟩ := hl
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  obtain ⟨p1, p2⟩ := p_range (by omega) d1 d2
  obtain ⟨a1, a2⟩ := T _ p1 p2
  have hxx := X m _ m1 m2 a1 a2
  rw [← hx] at hxx
  obtain ⟨t, ht⟩ : ∃ t, t = tau h (d / n) := ⟨_, rfl⟩
  rw [← ht] at a1 a2 hx H
  have t0 : 0 < t := by linarith
  have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have m2' : (m : ℝ) ≤ 2 := by exact_mod_cast m2
  have c := c1_pos h
  have ex : c1 h * Real.exp (-x) = t / m := by
    rw [Real.exp_neg, hx, Real.exp_log (by positivity)]; field_simp
  have r := (abs_le.1 (hr x (by linarith [(abs_le.1 hxx).1]) (abs_le.1 hxx).2)).2
  have r' : rate h n x ≤ (1 + θ) * (b0 h n * (t / m)) := by rw [← ex]; linarith
  have A0 : 0 < A := by
    by_contra q
    have : A * (3 * (n : ℝ) ^ h * Real.exp (n * BallsFill.mean h (d / n) + t * (√n * level h n x))) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 q) (by positivity)
    have := Real.exp_pos (-((m + θ) * rate h n x)); linarith
  refine ⟨A0, ?_⟩
  have L := Real.log_le_log (by positivity) H
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_mul A0.ne' (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, lvl] at L
  have g1 : Real.log 3 ≤ 3 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have g2 : -3 ≤ Real.log (1 / 2) := by rw [one_div, Real.log_inv]; have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have g3 : (m + θ) * rate h n x ≤ t * b0 h n + 3 * t * θ * b0 h n := by
    calc _ ≤ (m + θ) * ((1 + θ) * (b0 h n * (t / m))) := by gcongr
      _ = ((1 + θ / m) * (1 + θ)) * (t * b0 h n) := by field_simp
      _ ≤ ((1 + θ) * (1 + θ)) * (t * b0 h n) := by gcongr; exact div_le_self th0.le m1'
      _ ≤ (1 + 3 * θ) * (t * b0 h n) := by gcongr; nlinarith
      _ = _ := by ring
  have g4 : 3 * t * θ * b0 h n ≤ ε / 2 * b0 h n := by
    refine mul_le_mul_of_nonneg_right ?_ b1.le
    have : t * θ ≤ t₁ * θ := by gcongr
    linarith
  unfold price
  rw [← ht, ← hx]
  have g5 : (h : ℝ) * Real.log n + 6 ≤ (6 + h) * (1 + Real.log n) := by have : (0 : ℝ) ≤ h := Nat.cast_nonneg _; nlinarith
  linarith

end BallsPack
