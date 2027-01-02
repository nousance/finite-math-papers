module

public import Review.BallsBalanceProof.Letters

@[expose] public section

/-! The integral of the modulus and its Gaussian limit. -/

noncomputable section
namespace BallsBalance
open Finset MeasureTheory Matrix
open scoped Real

variable {r : ℕ} {L : Finset (Fin r → ℕ)}

/-- I_n(L). -/
def In (L : Finset (Fin r → ℕ)) (n : ℕ) : ℝ := ((2 * π) ^ r)⁻¹ * ∫ θ in cube r, ‖phi L θ‖ ^ n

theorem sqrt_div {c n : ℝ} (hc : 0 < c) : √(π / (c * n)) = √(π / c) * (√n)⁻¹ := by
  rw [← div_div, div_eq_mul_inv, Real.sqrt_mul (by positivity), Real.sqrt_inv]

/-- The decay rate. -/
def rate (L : Finset (Fin r → ℕ)) : ℝ := 1 / (4 * π ^ 2 * (#L : ℝ) ^ 2 * (1 + size L))

theorem Good.rate_pos (h : Good L) : 0 < rate L := by
  have := h.card_pos; have := size_nonneg L; unfold rate; positivity

theorem Good.phi_rate (h : Good L) {θ : Fin r → ℝ} (hθ : θ ∈ cube r) : ‖phi L θ‖ ≤ Real.exp (-(rate L * nrm θ)) := by
  have m0 := h.card_pos; have s0 := size_nonneg L; have p0 := Real.pi_pos
  refine (h.phi_upper hθ).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (nrm_nonneg _))))
  unfold rate
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [show 0 ≤ π ^ 2 * (#L : ℝ) ^ 2 by positivity, show 0 ≤ π ^ 2 * (#L : ℝ) ^ 2 * size L by positivity]

theorem Good.q_rate (h : Good L) (θ : Fin r → ℝ) : Real.exp (-(q L θ / 2)) ≤ Real.exp (-(rate L * nrm θ)) := by
  have m0 := h.card_pos; have s0 := size_nonneg L
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have h1 := h.q_lower θ
  have h2 : rate L ≤ 1 / (4 * (#L : ℝ) ^ 2) := by
    unfold rate
    apply one_div_le_one_div_of_le (by positivity)
    have p1 : 1 ≤ π ^ 2 := by nlinarith [Real.one_le_pi_div_two]
    have : 1 ≤ π ^ 2 * (1 + size L) := by nlinarith
    nlinarith [show 0 < (#L : ℝ) ^ 2 by positivity]
  have h3 := mul_le_mul_of_nonneg_right h2 (nrm_nonneg θ)
  have e : 1 / (2 * (#L : ℝ) ^ 2) * nrm θ = 2 * (1 / (4 * (#L : ℝ) ^ 2) * nrm θ) := by field_simp; ring
  linarith

theorem exp_pow (c x : ℝ) (n : ℕ) : Real.exp (-(c * x)) ^ n = Real.exp (-(c * n * x)) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

theorem Good.moment (h : Good L) : ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (f : (Fin r → ℝ) → ℝ) (K : ℝ), 0 ≤ K →
    (∀ θ ∈ cube r, |f θ| ≤ K * (‖phi L θ‖ ^ n * nrm θ)) →
    ((2 * π) ^ r)⁻¹ * |∫ θ in cube r, f θ| ≤ C * K / n * ((√(n : ℝ))⁻¹) ^ r := by
  have c0 := h.rate_pos
  refine ⟨((2 * π) ^ r)⁻¹ * (2 / rate L * √(π / (rate L / 2)) ^ r), by positivity, fun n hn f K K0 hf => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key := cube_le (f := f) (K := K * (2 / (rate L * n))) (c := rate L * n / 2) (by positivity) (by positivity)
    (fun θ hθ => by
      refine (hf θ hθ).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ K0
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (h.phi_rate hθ) n
      rw [exp_pow] at h1
      calc _ ≤ Real.exp (-(rate L * n * nrm θ)) * nrm θ := mul_le_mul_of_nonneg_right h1 (nrm_nonneg _)
        _ = nrm θ * Real.exp (-(rate L * n * nrm θ)) := mul_comm _ _
        _ ≤ _ := quad_le (by positivity))
  rw [show rate L * n / 2 = rate L / 2 * n by ring, sqrt_div (by positivity), mul_pow] at key
  calc _ ≤ ((2 * π) ^ r)⁻¹ * _ := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp

theorem pow_diff {x y b : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (hx : x ≤ b) (hy : y ≤ b) (n : ℕ) :
    |x ^ n - y ^ n| ≤ n * |x - y| * b ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b0 := x0.trans hx
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [e, Nat.add_sub_cancel]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg x0, abs_of_nonneg (pow_nonneg y0 n)]
    have h2 : |x - y| * y ^ n ≤ |x - y| * b ^ n := by gcongr
    have h1 : x * |x ^ n - y ^ n| ≤ n * |x - y| * b ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · calc x * |x ^ n - y ^ n| ≤ b * (n * |x - y| * b ^ (n - 1)) := by gcongr
          _ = n * |x - y| * (b ^ (n - 1) * b) := by ring
          _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hn]
    push_cast; linarith

theorem Good.gauss (h : Good L) : ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    |In L n - ((2 * π) ^ r)⁻¹ * ∫ θ : Fin r → ℝ, Real.exp (-(n / 2 * q L θ))| ≤ C / n * ((√(n : ℝ))⁻¹) ^ r := by
  obtain ⟨C₀, C0, near⟩ := h.near
  have c0 := h.rate_pos
  set c := rate L
  set E := Real.exp (c * (r * π ^ 2))
  refine ⟨((2 * π) ^ r)⁻¹ * (C₀ * E * (8 / c ^ 2) * √(π / (c / 4)) ^ r + 2 / c * √(π / (c / 2)) ^ r),
    by positivity, fun n hn => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have qr : ∀ θ : Fin r → ℝ, Real.exp (-(n / 2 * q L θ)) ≤ Real.exp (-(c * n * nrm θ)) := fun θ => by
    have := pow_le_pow_left₀ (Real.exp_pos _).le (h.q_rate θ) n
    rw [exp_pow, ← Real.exp_nat_mul] at this
    refine le_trans (le_of_eq ?_) this; congr 1; ring
  have ig : Integrable fun θ : Fin r → ℝ => Real.exp (-(n / 2 * q L θ)) :=
    (gauss_integrable (show 0 < c * n by positivity)).mono' (by fun_prop)
      (.of_forall fun θ => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact qr θ)
  have iphi : IntegrableOn (fun θ => ‖phi L θ‖ ^ n) (cube r) :=
    (by fun_prop : Continuous fun θ => ‖phi L θ‖ ^ n).continuousOn.integrableOn_compact cube_compact
  have inside : |∫ θ in cube r, (‖phi L θ‖ ^ n - Real.exp (-(n / 2 * q L θ)))| ≤
      C₀ * E * (8 / c ^ 2) / n * √(π / (c / 4 * n)) ^ r := by
    apply cube_le (by positivity) (by positivity)
    intro θ hθ
    have h1 := pow_diff (norm_nonneg (phi L θ)) (Real.exp_pos (-(q L θ / 2))).le (h.phi_rate hθ) (h.q_rate θ) n
    have e1 : Real.exp (-(q L θ / 2)) ^ n = Real.exp (-(n / 2 * q L θ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e1] at h1
    have h2 : Real.exp (-(c * nrm θ)) ^ (n - 1) ≤ E * Real.exp (-(c * n * nrm θ)) := by
      rw [exp_pow, ← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (cube_nrm hθ) c0.le
      rw [Nat.cast_sub hn]; push_cast; nlinarith
    have h3 := quart_le (c := c * n) (by positivity) (nrm_nonneg θ)
    calc _ ≤ n * |‖phi L θ‖ - Real.exp (-(q L θ / 2))| * Real.exp (-(c * nrm θ)) ^ (n - 1) := h1
      _ ≤ n * (C₀ * nrm θ ^ 2) * (E * Real.exp (-(c * n * nrm θ))) := by gcongr; exact near θ hθ
      _ = n * C₀ * E * (nrm θ ^ 2 * Real.exp (-(c * n * nrm θ))) := by ring
      _ ≤ n * C₀ * E * (8 / (c * n) ^ 2 * Real.exp (-(c * n / 4 * nrm θ))) := by gcongr
      _ = _ := by rw [show c * n / 4 = c / 4 * n by ring]; field_simp
  have outside : |∫ θ in (cube r)ᶜ, Real.exp (-(n / 2 * q L θ))| ≤ 2 / c / n * √(π / (c / 2 * n)) ^ r := by
    have i := (gauss_integrable (r := r) (show 0 < c / 2 * n by positivity)).const_mul (2 / c / n)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le i.integrableOn
      ((ae_restrict_iff' cube_meas.compl).mpr (.of_forall fun θ hθ => ?_))).trans
      ((setIntegral_le_integral i (.of_forall fun θ => by positivity)).trans (le_of_eq ?_))
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine (qr θ).trans ?_
      have h1 := quad_le (x := nrm θ) (show 0 < c * n by positivity)
      have h2 := out_nrm hθ
      calc _ ≤ nrm θ * Real.exp (-(c * n * nrm θ)) := le_mul_of_one_le_left (Real.exp_pos _).le h2
        _ ≤ _ := h1
        _ = _ := by rw [show c * n / 2 = c / 2 * n by ring, div_div]
    · rw [integral_const_mul, gauss_integral]
  have split := integral_add_compl (f := fun θ : Fin r → ℝ => Real.exp (-(n / 2 * q L θ))) cube_meas ig
  have e : In L n - ((2 * π) ^ r)⁻¹ * ∫ θ : Fin r → ℝ, Real.exp (-(n / 2 * q L θ)) =
      ((2 * π) ^ r)⁻¹ * ((∫ θ in cube r, (‖phi L θ‖ ^ n - Real.exp (-(n / 2 * q L θ)))) -
        ∫ θ in (cube r)ᶜ, Real.exp (-(n / 2 * q L θ))) := by
    rw [integral_sub iphi ig.integrableOn, ← split, In]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < ((2 * π) ^ r)⁻¹)]
  rw [sqrt_div (by positivity), mul_pow] at inside outside
  calc _ ≤ ((2 * π) ^ r)⁻¹ * (_ + _) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add inside outside)) (by positivity)
    _ = _ := by field_simp

/-- The integral is at least of the Gaussian order. -/
theorem Good.lower (h : Good L) : ∃ c, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * ((√(n : ℝ))⁻¹) ^ r ≤ In L n := by
  have s0 := size_nonneg L
  set K := 2 * size L * r + 1 with hK
  have K0 : 0 < K := by positivity
  set d := (√(2 * K))⁻¹ with hd
  have d0 : 0 < d := by positivity
  have d2 : d ^ 2 = 1 / (2 * K) := by rw [hd, inv_pow, Real.sq_sqrt (by positivity), one_div]
  have d1 : d ≤ 1 := by
    rw [hd]; apply inv_le_one_of_one_le₀; rw [Real.one_le_sqrt]; nlinarith [show 0 ≤ 2 * size L * r by positivity]
  refine ⟨((2 * π) ^ r)⁻¹ * ((2 * d) ^ r * (1 / 2)), by positivity, fun n hn => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have sn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr n1
  set e := d * (√(n : ℝ))⁻¹ with he
  have e0 : 0 < e := by positivity
  have e1 : e ≤ 1 := by
    rw [he]; exact mul_le_one₀ d1 (by positivity) (inv_le_one_of_one_le₀ sn)
  have e2 : n * e ^ 2 = 1 / (2 * K) := by
    rw [he, mul_pow, d2, inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  set box : Set (Fin r → ℝ) := Set.Icc (fun _ => -e) (fun _ => e)
  have sub : box ⊆ cube r := by
    have : e ≤ π := by linarith [Real.one_le_pi_div_two]
    exact Set.Icc_subset_Icc (fun _ => by simpa using this) (fun _ => this)
  have low : ∀ θ ∈ box, 1 / 2 ≤ ‖phi L θ‖ ^ n := by
    intro θ hθ
    have h1 : nrm θ ≤ r * e ^ 2 := by
      refine (sum_le_card_nsmul _ _ (e ^ 2) fun a _ => ?_).trans (by simp)
      exact sq_le_sq' (hθ.1 a) (hθ.2 a)
    have h2 := h.phi_lower θ
    have h3 := (h.q_upper θ).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    have h4 : 1 - 1 / (2 * n) ≤ ‖phi L θ‖ := by
      have : 2 * size L * (r * e ^ 2) ≤ 1 / (2 * n) := by
        have a1 : 2 * size L * (r * e ^ 2) ≤ K * e ^ 2 := by rw [hK]; nlinarith [sq_nonneg e]
        have a2 : K * e ^ 2 = 1 / (2 * n) := by
          have : e ^ 2 = 1 / (2 * K) / n := by rw [← e2]; field_simp
          rw [this]; field_simp
        linarith
      have := one_sub_phi L θ
      linarith
    have b := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ)))) (by
      have : 1 / (2 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith) n
    have b' : 1 + (n : ℝ) * -(1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp; norm_num
    rw [b'] at b
    refine b.trans (pow_le_pow_left₀ ?_ (by linarith) n)
    have : 1 / (2 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have cont : Continuous fun θ => ‖phi L θ‖ ^ n := by fun_prop
  have vol : volume.real box = (2 * e) ^ r := by
    rw [measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
    simp only [sub_neg_eq_add]
    rw [prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]; ring
  have k1 : (2 * e) ^ r * (1 / 2) ≤ ∫ θ in box, ‖phi L θ‖ ^ n := by
    rw [← vol, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
      (cont.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc low
  have k2 : ∫ θ in box, ‖phi L θ‖ ^ n ≤ ∫ θ in cube r, ‖phi L θ‖ ^ n :=
    setIntegral_mono_set (cont.continuousOn.integrableOn_compact cube_compact)
      (.of_forall fun θ => by positivity) (.of_forall sub)
  unfold In
  calc _ = ((2 * π) ^ r)⁻¹ * ((2 * e) ^ r * (1 / 2)) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (k1.trans k2) (by positivity)

end BallsBalance
