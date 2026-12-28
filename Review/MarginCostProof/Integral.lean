module

public import Review.MarginCostProof.Rate

@[expose] public section

/-! # The integral of the column powers -/

noncomputable section
namespace MarginCost
open Finset MeasureTheory Filter
open scoped Real Topology

/-- The product of the reciprocal widths of all lines. -/
def norma (p : ℝ) (M n : ℕ) : ℝ := (width p M)⁻¹ ^ n * (width p n)⁻¹ ^ M

lemma norma_nonneg (p : ℝ) (M n : ℕ) : 0 ≤ norma p M n := by
  unfold norma width; positivity

lemma le_norma {p : ℝ} {M n : ℕ} (a : 0 < width p M) (b : 0 < width p n) {x c : ℝ}
    (h : x * (width p M ^ n * width p n ^ M) ≤ c) : x ≤ c * norma p M n := by
  unfold norma
  rw [inv_pow, inv_pow, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h

theorem integral_rate {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∫ y : Fin M → T, Psi p y ^ n ≤ Real.exp (ε * n) * norma p M n := by
  set r := ε / 6 with hr
  have r0 : 0 < r := by positivity
  obtain ⟨θ, t0, t1, hJ⟩ := J_rate hη r0
  set c := θ * (η * (1 / 2)) with hc
  have c0 : 0 < c := by positivity
  have growth : ∀ᶠ N : ℕ in atTop, (2 * Real.exp 8 * (1 + (N : ℝ) * N)) ^ 2 + 1 ≤ Real.exp (ε / 2 * N) := by
    have h1 : Tendsto (fun x : ℝ => (x ^ 6) * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6
    have h2 : Tendsto (fun N : ℕ => ε / 2 * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hε)
    have h3 := (h1.comp h2).eventually (gt_mem_nhds (zero_lt_one' ℝ))
    have h4 : ∀ᶠ N : ℕ in atTop, ((4 * Real.exp 8) ^ 2 + 1) / (ε / 2) ^ 6 ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [h3, h4, eventually_ge_atTop 1] with N a b n1
    have N1 : (1 : ℝ) ≤ N := by exact_mod_cast n1
    simp only [Function.comp] at a
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at a
    refine le_trans ?_ a.le
    rw [div_le_iff₀ (by positivity)] at b
    have N2 : (1 : ℝ) ≤ (N : ℝ) * N := by nlinarith
    calc (2 * Real.exp 8 * (1 + (N : ℝ) * N)) ^ 2 + 1
        ≤ (2 * Real.exp 8 * ((N : ℝ) * N + N * N)) ^ 2 + (N * N) ^ 2 := by
          have : (1 : ℝ) ≤ ((N : ℝ) * N) ^ 2 := one_le_pow₀ N2
          gcongr
      _ = ((4 * Real.exp 8) ^ 2 + 1) * N ^ 4 := by ring
      _ ≤ (N * (ε / 2) ^ 6) * N ^ 4 := by gcongr
      _ = (ε / 2) ^ 6 * N ^ 5 := by ring
      _ ≤ (ε / 2) ^ 6 * N ^ 6 := by gcongr; norm_num
      _ = _ := by rw [mul_pow]
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hJ.and (growth.and
    ((eventually_sqrt_le_exp (half_pos c0) one_pos).and (eventually_ge_atTop 2))))
  refine ⟨M₀, ?_⟩
  intro M n hM hn p h1 h2
  obtain ⟨JM, -, wM, M2⟩ := hM₀ M hM
  obtain ⟨Jn, Gn, wn, -⟩ := hM₀ n (hM.trans hn)
  have v := variance_lower hη h1 h2
  have v0 : 0 < p * (1 - p) := lt_of_lt_of_le (by positivity) v
  have v1 := variance_upper p
  have WM := width_pos hη h1 h2 (by omega : 0 < M)
  have Wn := width_pos hη h1 h2 (by omega : 0 < n)
  have m0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have mn : (M : ℝ) ≤ n := by exact_mod_cast hn
  have s1 : 0 ≤ (1 - θ) * (p * (1 - p)) := mul_nonneg (by linarith) v0.le
  have s2 : (1 - θ) * (p * (1 - p)) ≤ 1 := by nlinarith
  refine (integral_split (M := M) (n := n) t0.le (by linarith) (by linarith)).trans ?_
  have tail : Real.exp (-(θ * (p * (1 - p)) * M * n)) ≤ 1 * norma p M n := by
    apply le_norma WM Wn
    have a : width p M ^ n ≤ Real.exp (c / 2 * M * n) := by
      calc _ ≤ (1 * Real.exp (c / 2 * M)) ^ n :=
            pow_le_pow_left₀ WM.le ((width_le p M).trans wM) n
        _ = _ := by rw [one_mul, ← Real.exp_natCast_mul]; congr 1; ring
    have b : width p n ^ M ≤ Real.exp (c / 2 * M * n) := by
      calc _ ≤ (1 * Real.exp (c / 2 * n)) ^ M :=
            pow_le_pow_left₀ Wn.le ((width_le p n).trans wn) M
        _ = _ := by rw [one_mul, ← Real.exp_natCast_mul]; congr 1; ring
    calc _ ≤ Real.exp (-(θ * (p * (1 - p)) * M * n)) *
          (Real.exp (c / 2 * M * n) * Real.exp (c / 2 * M * n)) := by gcongr
      _ = Real.exp (-(θ * (p * (1 - p)) * M * n) + (c / 2 * M * n + c / 2 * M * n)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp 0 := by
          apply Real.exp_le_exp.2
          have : c * (M * n) ≤ θ * (p * (1 - p)) * (M * n) := by rw [hc]; gcongr
          linarith
      _ = 1 := Real.exp_zero
  have one : ∀ {m N : ℕ}, m ≤ n → N ≤ n →
      J ((1 - θ) * (p * (1 - p)) * N) ≤ (1 + r) * (width p N)⁻¹ →
      0 < width p N →
      side m ((1 - θ) * (p * (1 - p)) * N) ≤
        2 * Real.exp 8 * (1 + (n : ℝ) * n) * (Real.exp (r * n) * (width p N)⁻¹ ^ m) := by
    intro m N hm hN hJN hW
    have hN' : (N : ℝ) ≤ n := by exact_mod_cast hN
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    refine (side_le m (by positivity)).trans ?_
    have pw : J ((1 - θ) * (p * (1 - p)) * N) ^ m ≤ Real.exp (r * n) * (width p N)⁻¹ ^ m := by
      calc _ ≤ ((1 + r) * (width p N)⁻¹) ^ m := pow_le_pow_left₀ (J_nonneg _) hJN m
        _ = (1 + r) ^ m * (width p N)⁻¹ ^ m := mul_pow _ _ _
        _ ≤ Real.exp r ^ m * (width p N)⁻¹ ^ m := by
            have := Real.add_one_le_exp r
            gcongr; linarith
        _ = Real.exp (r * m) * (width p N)⁻¹ ^ m := by
            rw [← Real.exp_natCast_mul]; congr 2; ring
        _ ≤ _ := by gcongr
    have wt : (1 - θ) * (p * (1 - p)) * N * m ≤ (n : ℝ) * n := by
      calc _ ≤ 1 * (n : ℝ) * n := by gcongr
        _ = _ := by ring
    have := pow_nonneg (J_nonneg ((1 - θ) * (p * (1 - p)) * N)) m
    gcongr
  have A := one hn le_rfl (Jn p h1 h2) Wn
  have B := one le_rfl hn (JM p h1 h2) WM
  have prod : side M ((1 - θ) * (p * (1 - p)) * n) * side n ((1 - θ) * (p * (1 - p)) * M) ≤
      (2 * Real.exp 8 * (1 + (n : ℝ) * n)) ^ 2 * Real.exp (2 * r * n) * norma p M n := by
    refine (mul_le_mul A B (side_nonneg _ _) (by positivity)).trans (le_of_eq ?_)
    unfold norma
    rw [show 2 * r * (n : ℝ) = r * n + r * n by ring, Real.exp_add]; ring
  have N0 := norma_nonneg p M n
  have e1 : 1 ≤ Real.exp (2 * r * n) := Real.one_le_exp (by positivity)
  calc _ ≤ (2 * Real.exp 8 * (1 + (n : ℝ) * n)) ^ 2 * Real.exp (2 * r * n) * norma p M n +
        1 * norma p M n := add_le_add prod tail
    _ ≤ ((2 * Real.exp 8 * (1 + (n : ℝ) * n)) ^ 2 + 1) * Real.exp (2 * r * n) * norma p M n := by
        have := mul_le_mul_of_nonneg_right e1 N0
        linarith
    _ ≤ Real.exp (ε / 2 * n) * Real.exp (2 * r * n) * norma p M n := by gcongr
    _ ≤ Real.exp (ε * n) * norma p M n := by
        rw [← Real.exp_add]
        gcongr
        rw [hr]
        linarith [mul_pos hε n0]

/-- The additional constant term leaves the exponent unchanged. -/
theorem integral_extra {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M n : ℕ, M₀ ≤ M → M ≤ n → ∀ p, η ≤ p → p ≤ 1 - η →
      ∫ y : Fin M → T, (Psi p y + 2 * ((M : ℝ) ^ 10)⁻¹) ^ n ≤ Real.exp (ε * n) * norma p M n := by
  set r := ε / 4 with hr
  have r0 : 0 < r := by positivity
  obtain ⟨M₀, h0⟩ := integral_rate hη (half_pos hε)
  obtain ⟨M₁, h1⟩ := exists_nat_ge (4 * (1 + 1 / r))
  obtain ⟨M₂, h2⟩ := exists_nat_ge (4 / ε)
  refine ⟨max (max M₀ 2) (max M₁ M₂), ?_⟩
  intro M n hM hn p p1 p2
  have k0 : M₀ ≤ M := by omega
  have k2 : 2 ≤ M := by omega
  have k1 : (M₁ : ℝ) ≤ M := by exact_mod_cast (by omega : M₁ ≤ M)
  have k3 : (M₂ : ℝ) ≤ M := by exact_mod_cast (by omega : M₂ ≤ M)
  have m2 : (2 : ℝ) ≤ M := by exact_mod_cast k2
  have mn : (M : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have WM := width_pos hη p1 p2 (by omega : 0 < M)
  have Wn := width_pos hη p1 p2 (by omega : 0 < n)
  set b := 2 * ((M : ℝ) ^ 10)⁻¹ with hb
  have b0 : 0 < b := by positivity
  have pt : ∀ y : Fin M → T, (Psi p y + b) ^ n ≤
      Real.exp (r * n) * Psi p y ^ n + ((1 + 1 / r) * b) ^ n := by
    intro y
    have P0 := Psi_nonneg p y
    have e0 : Real.exp (r * n) = Real.exp r ^ n := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    by_cases h : b ≤ r * Psi p y
    · have : (Psi p y + b) ^ n ≤ Real.exp (r * n) * Psi p y ^ n := by
        rw [e0, ← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [Real.add_one_le_exp r]
      have : 0 ≤ ((1 + 1 / r) * b) ^ n := by positivity
      linarith
    · push Not at h
      have : (Psi p y + b) ^ n ≤ ((1 + 1 / r) * b) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        have : Psi p y ≤ 1 / r * b := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ r0]; linarith
        linarith
      have : 0 ≤ Real.exp (r * n) * Psi p y ^ n := by positivity
      linarith
  have ext : ((1 + 1 / r) * b) ^ n ≤ 1 * norma p M n := by
    apply le_norma WM Wn
    have s0 : 0 ≤ Real.sqrt (2 * M) := Real.sqrt_nonneg _
    have a1 : width p M ^ n ≤ Real.sqrt (2 * M) ^ n := pow_le_pow_left₀ WM.le (width_le p M) n
    have a2 : width p n ^ M ≤ Real.sqrt (2 * M) ^ n :=
      (pow_le_pow_left₀ Wn.le (width_le p n) M).trans (width_power k2 hn)
    calc _ ≤ ((1 + 1 / r) * b) ^ n * (Real.sqrt (2 * M) ^ n * Real.sqrt (2 * M) ^ n) := by gcongr
      _ = ((1 + 1 / r) * b * (2 * M)) ^ n := by
          rw [← mul_pow, ← mul_pow, Real.mul_self_sqrt (by positivity)]
      _ ≤ 1 := by
          apply pow_le_one₀ (by positivity)
          have M10 : (0 : ℝ) < M ^ 10 := by positivity
          have : (1 + 1 / r) * b * (2 * M) = (4 * (1 + 1 / r)) * M / M ^ 10 := by
            rw [hb]; field_simp; ring
          rw [this, div_le_one M10]
          calc 4 * (1 + 1 / r) * (M : ℝ) ≤ M * M := by gcongr; linarith
            _ = (M : ℝ) ^ 2 := by ring
            _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have N0 := norma_nonneg p M n
  have H := h0 M n k0 hn p p1 p2
  have cont : Continuous fun y : Fin M → T => Psi p y := continuous_Psi p
  calc _ ≤ ∫ y : Fin M → T, (Real.exp (r * n) * Psi p y ^ n + ((1 + 1 / r) * b) ^ n) :=
        integral_mono (integrable_of_continuous (by fun_prop))
          (integrable_of_continuous (by fun_prop)) pt
    _ = Real.exp (r * n) * (∫ y : Fin M → T, Psi p y ^ n) + ((1 + 1 / r) * b) ^ n := by
        rw [integral_add (integrable_of_continuous (by fun_prop))
          (integrable_of_continuous (by fun_prop)), integral_const_mul]
        simp
    _ ≤ Real.exp (r * n) * (Real.exp (ε / 2 * n) * norma p M n) + 1 * norma p M n := by gcongr
    _ = (Real.exp (3 * r * n) + 1) * norma p M n := by
        rw [← mul_assoc, ← Real.exp_add, show r * n + ε / 2 * n = 3 * r * (n : ℝ) by rw [hr]; ring]
        ring
    _ ≤ _ := by
        gcongr
        have e2 : 1 ≤ r * n := by
          rw [div_le_iff₀ hε] at h2
          have : (4 : ℝ) ≤ n * ε := 
            h2.trans (mul_le_mul_of_nonneg_right (by linarith) hε.le)
          rw [hr]; linarith
        have e3 : 1 ≤ Real.exp (3 * r * n) := Real.one_le_exp (by positivity)
        have e4 : 2 ≤ Real.exp (r * n) := by linarith [Real.add_one_le_exp (r * (n : ℝ))]
        calc Real.exp (3 * r * n) + 1 ≤ 2 * Real.exp (3 * r * n) := by linarith
          _ ≤ Real.exp (r * n) * Real.exp (3 * r * n) := by gcongr
          _ = _ := by rw [← Real.exp_add]; congr 1; rw [hr]; ring

end MarginCost
