module

public import Review.MarginCostProof.Split
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # The normalizing factor

The reciprocal of the Gaussian width of one line, and the estimate of the
circle integral with the exact constant. -/

noncomputable section
namespace MarginCost
open Finset MeasureTheory Filter
open scoped Real Topology

/-- The standard deviation of a sum of N bits, times the square root of 2π. -/
def width (p : ℝ) (N : ℕ) : ℝ := Real.sqrt (2 * π * (p * (1 - p)) * N)

lemma variance_lower {η p : ℝ} (hη : 0 < η) (h1 : η ≤ p) (h2 : p ≤ 1 - η) :
    η * (1 / 2) ≤ p * (1 - p) := by
  nlinarith

lemma variance_upper (p : ℝ) : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]

lemma width_pos {η p : ℝ} (hη : 0 < η) (h1 : η ≤ p) (h2 : p ≤ 1 - η) {N : ℕ} (hN : 0 < N) :
    0 < width p N := by
  have := variance_lower hη h1 h2
  have : 0 < p * (1 - p) := by linarith
  have := Real.pi_pos
  unfold width; positivity

lemma width_le (p : ℝ) (N : ℕ) : width p N ≤ Real.sqrt (2 * N) := by
  apply Real.sqrt_le_sqrt
  have := variance_upper p
  have h := Real.pi_le_four
  have := Real.pi_pos
  have a : 2 * π * (p * (1 - p)) ≤ 2 := by nlinarith
  gcongr

lemma cos_near {θ : ℝ} (hθ : θ < 1) : ∃ δ > 0, ∀ x : ℝ, |x| ≤ δ →
    θ * (2 * π ^ 2 * x ^ 2) ≤ 1 - Real.cos (2 * π * x) := by
  refine ⟨min 1 (1 - θ) / 8, by have := sub_pos.2 hθ; positivity, ?_⟩
  intro x hx
  have m1 : min 1 (1 - θ) ≤ 1 := min_le_left _ _
  have m2 : min 1 (1 - θ) ≤ 1 - θ := min_le_right _ _
  have p4 := Real.pi_le_four
  have p0 := Real.pi_pos
  have hy : |2 * π * x| ≤ min 1 (1 - θ) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 2 * π * |x| ≤ 2 * 4 * (min 1 (1 - θ) / 8) := by gcongr
      _ = _ := by ring
  have b := Real.cos_bound (hy.trans m1)
  have b' := (abs_le.1 b).2
  set y := 2 * π * x with yd
  have e : 2 * π ^ 2 * x ^ 2 = y ^ 2 / 2 := by rw [yd]; ring
  rw [e]
  have y2 : |y| ^ 4 ≤ (1 - θ) * y ^ 2 := by
    have a0 := abs_nonneg y
    have a1 : |y| ^ 2 ≤ 1 - θ := by nlinarith
    calc |y| ^ 4 = |y| ^ 2 * |y| ^ 2 := by ring
      _ ≤ (1 - θ) * |y| ^ 2 := by gcongr
      _ = _ := by rw [sq_abs]
  nlinarith [sq_nonneg y, mul_nonneg (sub_pos.2 hθ).le (sq_nonneg y)]

lemma eventually_sqrt_le_exp {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, Real.sqrt (2 * N) ≤ a * Real.exp (c * N) := by
  have h1 : Tendsto (fun x : ℝ => (x ^ 1) * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun N : ℕ => c * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h3 := (h1.comp h2).eventually (gt_mem_nhds (show 0 < a * c / 2 by positivity))
  filter_upwards [h3, eventually_ge_atTop 1] with N hN hN1
  simp only [Function.comp, pow_one] at hN
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have e : Real.exp (-(c * N)) * Real.exp (c * N) = 1 := by rw [← Real.exp_add]; simp
  have step : c * N < a * c / 2 * Real.exp (c * N) := by
    calc c * (N : ℝ) = c * N * Real.exp (-(c * N)) * Real.exp (c * N) := by rw [mul_assoc, e, mul_one]
      _ < _ := by gcongr
  have : (2 * N : ℝ) ≤ a * Real.exp (c * N) := by
    have : c * (2 * N) ≤ c * (a * Real.exp (c * N)) := by linarith
    exact le_of_mul_le_mul_left this hc
  refine le_trans ?_ this
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

/-- The circle integral is at most the reciprocal width, up to a factor near one. -/
theorem J_rate {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ θ, 0 < θ ∧ θ < 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ p, η ≤ p → p ≤ 1 - η →
      J ((1 - θ) * (p * (1 - p)) * N) ≤ (1 + ε) * (width p N)⁻¹ := by
  set r := 1 + ε / 2 with hr
  have r1 : 1 < r := by linarith
  have r0 : 0 < r := by linarith
  set θ := 1 - r⁻¹ with hθ
  have rinv : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ r1
  have rinv0 : 0 < r⁻¹ := inv_pos.2 r0
  obtain ⟨δ, δ0, hδ⟩ := cos_near rinv
  refine ⟨θ, by linarith, by linarith, ?_⟩
  have c0 : 0 < 8 * δ ^ 2 * (r⁻¹ * (η * (1 / 2))) := by positivity
  filter_upwards [eventually_sqrt_le_exp c0 (half_pos hε), eventually_ge_atTop 1] with N hN hN1 p h1 h2
  have v := variance_lower hη h1 h2
  have v0 : 0 < p * (1 - p) := lt_of_lt_of_le (by positivity) v
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have w0 := width_pos hη h1 h2 hN1
  have e1 : 1 - θ = r⁻¹ := by rw [hθ]; ring
  rw [e1]
  refine (J_upper (θ := r⁻¹) (δ := δ) (by positivity) rinv0 δ0 fun x _ => hδ x).trans ?_
  have sq : Real.sqrt (2 * π * (r⁻¹ * (r⁻¹ * (p * (1 - p)) * N))) = r⁻¹ * width p N := by
    unfold width
    rw [show 2 * π * (r⁻¹ * (r⁻¹ * (p * (1 - p)) * N)) = r⁻¹ ^ 2 * (2 * π * (p * (1 - p)) * N) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq rinv0.le]
  rw [sq, mul_inv, inv_inv]
  have small : Real.exp (-(8 * δ ^ 2 * (r⁻¹ * (p * (1 - p)) * N))) ≤ ε / 2 * (width p N)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ w0, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    calc width p N ≤ _ := width_le p N
      _ ≤ _ := hN
      _ ≤ Real.exp (8 * δ ^ 2 * (r⁻¹ * (p * (1 - p)) * N)) * (ε / 2) := by
          rw [mul_comm]
          have : 8 * δ ^ 2 * (r⁻¹ * (η * (1 / 2))) * (N : ℝ) ≤
              8 * δ ^ 2 * (r⁻¹ * (p * (1 - p)) * N) := by
            calc _ = 8 * δ ^ 2 * (r⁻¹ * (η * (1 / 2)) * N) := by ring
              _ ≤ _ := by gcongr
          gcongr
  calc _ ≤ r * (width p N)⁻¹ + ε / 2 * (width p N)⁻¹ := by gcongr
    _ = _ := by rw [hr]; ring

/-- For large heights the crude size of the inverse normalizer is a power of the height. -/
lemma width_power {M n : ℕ} (hM : 2 ≤ M) (hMn : M ≤ n) :
    Real.sqrt (2 * n) ^ M ≤ Real.sqrt (2 * M) ^ n := by
  have m0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have m2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have mn : (M : ℝ) ≤ n := by exact_mod_cast hMn
  have h := Real.log_div_self_antitoneOn (a := 2 * M) (b := 2 * n)
    (show Real.exp 1 ≤ 2 * M by linarith [Real.exp_one_lt_d9])
    (show Real.exp 1 ≤ 2 * n by linarith [Real.exp_one_lt_d9]) (by linarith)
  simp only at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have l : M * Real.log (Real.sqrt (2 * n)) ≤ n * Real.log (Real.sqrt (2 * M)) := by
    rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity)]; linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  exact l

end MarginCost
