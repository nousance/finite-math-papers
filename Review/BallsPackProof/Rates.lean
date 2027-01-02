module

public import Review.BallsBothProof.Levels

@[expose] public section

/-! The expected number of high scores, uniformly in a slowly growing range of x. -/

noncomputable section
namespace BallsPack
open Finset Filter Topology
open BallsRows (level rate)

/-- u₀ = sqrt((2 h - 1) log n), b₀ = sqrt n / u₀, c₁ = 1 / (h! sqrt(2 pi)). -/
def u0 (h n : ℕ) : ℝ := √((2 * h - 1) * Real.log n)
def b0 (h n : ℕ) : ℝ := √n / u0 h n
def c1 (h : ℕ) : ℝ := 1 / (h.factorial * √(2 * Real.pi))

lemma c1_pos (h : ℕ) : 0 < c1 h := by unfold c1; positivity

lemma log_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma u0_top {h : ℕ} (hh : 1 ≤ h) : Tendsto (u0 h) atTop atTop := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  exact Real.tendsto_sqrt_atTop.comp (log_top.const_mul_atTop (by linarith))

lemma u0_ge {h n : ℕ} (hh : 1 ≤ h) (l : 0 ≤ Real.log n) : √(Real.log n) ≤ u0 h n := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  exact Real.sqrt_le_sqrt (by nlinarith)

lemma range_small {h : ℕ} (hh : 1 ≤ h) (x₁ : ℝ) : Tendsto (fun n : ℕ => (2 * Real.log (Real.log n) + 2 + |x₁|) / u0 h n) atTop (𝓝 0) := by
  have a : Tendsto (fun t : ℝ => Real.log t / t ^ (1 / 2 : ℝ)) atTop (𝓝 0) := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have b := a.comp log_top
  have c : Tendsto (fun n : ℕ => (2 + |x₁|) / u0 h n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (u0_top hh)
  have d : Tendsto (fun n : ℕ => 2 * (Real.log (Real.log n) / (Real.log n) ^ (1 / 2 : ℝ)) + (2 + |x₁|) / u0 h n) atTop (𝓝 0) := by
    simpa using (b.const_mul 2).add c
  refine squeeze_zero' ?_ ?_ d
  · filter_upwards [(Real.tendsto_log_atTop.comp log_top).eventually_ge_atTop 0] with n hn
    simp only [Function.comp] at hn
    unfold u0; positivity
  · filter_upwards [(Real.tendsto_log_atTop.comp log_top).eventually_ge_atTop 0, log_top.eventually_ge_atTop 1] with n hn l1
    simp only [Function.comp] at hn
    have s : 0 < √(Real.log n) := Real.sqrt_pos.2 (by linarith)
    have g := u0_ge hh (show 0 ≤ Real.log n by linarith)
    rw [← Real.sqrt_eq_rpow, add_assoc, add_div]
    gcongr
    rw [mul_div_assoc]
    gcongr

lemma choose_near (h : ℕ) : Tendsto (fun n : ℕ => (n.choose h : ℝ) * h.factorial / (n : ℝ) ^ h) atTop (𝓝 1) := by
  have a : Tendsto (fun n : ℕ => (1 - (h : ℝ) / n) ^ h) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) (a := (h : ℝ)))).pow h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (h + 1)] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have b := Nat.pow_le_choose (α := ℝ) h n
    rw [div_le_iff₀ (by positivity)] at b
    rw [le_div_iff₀ (by positivity), ← mul_pow]
    refine le_trans ?_ b
    have hn' : (h : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have : (1 - (h : ℝ) / n) * n = n - h := by field_simp
    rw [this, Nat.cast_sub (by omega)]; push_cast
    exact pow_le_pow_left₀ (by linarith) (by linarith) h
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one (by positivity)]
    have := Nat.choose_le_pow_div (α := ℝ) h n
    rwa [le_div_iff₀ (by positivity)] at this

set_option maxHeartbeats 1000000 in
/-- The rate is (1 + o(1)) b₀ e^(-x) / (h! sqrt(2 pi)), uniformly for x between -2 log log n - 2 and a constant. -/
theorem rate_asymp {h : ℕ} (hh : 1 ≤ h) (x₁ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ x, -(2 * Real.log (Real.log n) + 2) ≤ x → x ≤ x₁ →
    |rate h n x - c1 h * b0 h n * Real.exp (-x)| ≤ ε * (c1 h * b0 h n * Real.exp (-x)) := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨θ, t0, t1, t2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 4 * θ ≤ ε := ⟨min (1 / 4) (ε / 4), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 4 : ℝ) (ε / 4)]⟩
  filter_upwards [(choose_near h).eventually_const_le (show 1 - θ < 1 by linarith), (range_small hh x₁).eventually_le_const t0, (u0_top hh).eventually_ge_atTop (4 / θ),
    (Real.tendsto_log_atTop.comp log_top).eventually_ge_atTop 0, eventually_ge_atTop 1] with n hC hs hu ll n1 x hx hx'
  simp only [Function.comp] at ll
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  obtain ⟨v, hv⟩ : ∃ v, v = u0 h n := ⟨_, rfl⟩
  have v4 : 4 ≤ v := by
    rw [hv]; refine le_trans ?_ hu; rw [le_div_iff₀ t0]; linarith
  have v0 : 0 < v := by linarith
  have v2 : v ^ 2 = (2 * h - 1) * Real.log n := by
    rw [hv]; unfold u0; refine Real.sq_sqrt (mul_nonneg (by linarith) (Real.log_nonneg (by exact_mod_cast n1)))
  obtain ⟨t, ht⟩ : ∃ t, t = x / v := ⟨_, rfl⟩
  have tv : t * v = x := by rw [ht]; field_simp
  have ts : |t| ≤ θ := by
    refine le_trans ?_ hs
    rw [ht, abs_div, abs_of_pos v0, ← hv]
    gcongr
    rw [abs_le]; have := neg_abs_le x₁; have := le_abs_self x₁; have := abs_nonneg x₁
    constructor <;> linarith
  obtain ⟨ta, tb⟩ := abs_le.1 ts
  have eu : level h n x = v + t := by rw [ht, hv]; rfl
  obtain ⟨u, hu'⟩ : ∃ u, u = v + t := ⟨_, rfl⟩
  have u1 : 1 ≤ u := by linarith
  have u00 : 0 < u := by linarith
  have mi := BallsGumbel.mills u00
  -- the density
  have ph : BallsGumbel.phi u = (√(2 * Real.pi))⁻¹ * ((√n / (n : ℝ) ^ h) * Real.exp (-x) * Real.exp (-(t ^ 2 / 2))) := by
    unfold BallsGumbel.phi
    congr 1
    have e1 : √n / (n : ℝ) ^ h = Real.exp (-(v ^ 2 / 2)) := by
      rw [v2, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub n0, Real.rpow_def_of_pos n0]; congr 1; ring
    rw [e1, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hu', ← tv]; ring
  obtain ⟨m, hm⟩ : ∃ m, m = c1 h * b0 h n * Real.exp (-x) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; unfold b0; rw [← hv]; have := c1_pos h; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = (n.choose h : ℝ) * h.factorial / (n : ℝ) ^ h := ⟨_, rfl⟩
  have A1 : A ≤ 1 := by
    rw [hA, div_le_one (by positivity)]
    have := Nat.choose_le_pow_div (α := ℝ) h n
    rwa [le_div_iff₀ (by positivity)] at this
  rw [← hA] at hC
  have key : (n.choose h : ℝ) * (BallsGumbel.phi u / u) = m * A * Real.exp (-(t ^ 2 / 2)) * (v / u) := by
    rw [ph, hm, hA]; unfold c1 b0; rw [← hv]; field_simp
  have R : rate h n x = n.choose h * BallsGumbel.Q u := by unfold rate; rw [eu, hu']
  have q0 : 0 ≤ BallsGumbel.Q u := by unfold BallsGumbel.Q; positivity
  have c0 : (0 : ℝ) ≤ n.choose h := Nat.cast_nonneg _
  have A0 : 0 ≤ A := by linarith
  have E1 : Real.exp (-(t ^ 2 / 2)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
  have E2 : 1 - θ ≤ Real.exp (-(t ^ 2 / 2)) := by
    have := Real.add_one_le_exp (-(t ^ 2 / 2))
    nlinarith [sq_abs t, abs_nonneg t]
  have V1 : v / u ≤ 1 + 2 * θ := by rw [div_le_iff₀ u00, hu']; nlinarith
  have V2 : 1 - θ ≤ v / u := by rw [le_div_iff₀ u00, hu']; nlinarith
  rw [← hm, R, abs_le]
  constructor
  · have a1 := mul_le_mul_of_nonneg_left mi.2 c0
    rw [key] at a1
    have uu : 1 / u ^ 2 ≤ θ := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / θ ≤ u := by
        have h4 : 4 / θ ≤ v := by rw [hv]; exact hu
        have e : 4 / θ = 4 * (1 / θ) := by ring
        have : 4 ≤ 1 / θ := by rw [le_div_iff₀ t0]; linarith
        rw [e] at h4; linarith
      have : 1 ≤ θ * u := by rwa [div_le_iff₀' t0] at this
      nlinarith
    have g1 : (1 - θ) * (1 - θ) * (1 - θ) ≤ A * Real.exp (-(t ^ 2 / 2)) * (v / u) := by
      have : 0 ≤ 1 - θ := by linarith
      gcongr
    have g2 : m * ((1 - θ) * (1 - θ) * (1 - θ)) ≤ m * (A * Real.exp (-(t ^ 2 / 2)) * (v / u)) := mul_le_mul_of_nonneg_left g1 m0.le
    have g3 : (n.choose h : ℝ) * ((1 + 1 / u ^ 2) * BallsGumbel.Q u) ≤ (1 + θ) * (n.choose h * BallsGumbel.Q u) := by
      calc _ = (1 + 1 / u ^ 2) * (n.choose h * BallsGumbel.Q u) := by ring
        _ ≤ _ := by gcongr
    have g4 : (1 - 4 * θ) * m * (1 + θ) ≤ m * ((1 - θ) * (1 - θ) * (1 - θ)) := by
      have : (1 - 4 * θ) * (1 + θ) ≤ (1 - θ) * (1 - θ) * (1 - θ) := by nlinarith [mul_nonneg t0.le t0.le, mul_nonneg (mul_nonneg t0.le t0.le) t0.le]
      nlinarith
    have g5 : (1 - 4 * θ) * m ≤ n.choose h * BallsGumbel.Q u := by
      have : (1 + θ) * ((1 - 4 * θ) * m) ≤ (1 + θ) * (n.choose h * BallsGumbel.Q u) := by nlinarith
      exact le_of_mul_le_mul_left this (by linarith)
    nlinarith
  · have a1 := mul_le_mul_of_nonneg_left mi.1 c0
    rw [key] at a1
    have g1 : A * Real.exp (-(t ^ 2 / 2)) * (v / u) ≤ 1 * 1 * (1 + 2 * θ) := by gcongr
    have g2 := mul_le_mul_of_nonneg_left g1 m0.le
    nlinarith

end BallsPack
