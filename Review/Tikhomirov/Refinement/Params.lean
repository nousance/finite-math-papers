module

public import Review.Tikhomirov.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Proposition 4.10: the parameters and the numerical inequalities

The choice of `μ`, `η = μ⁴` and `n₀` in the proof of Proposition 4.10
(TeX 1320-1329) of Tikhomirov, "Singularity of random Bernoulli matrices", and
every numerical inequality the proof uses, so that the probabilistic files
only quote them.

* `mu M ε = exp(-16 M / ε) / (24 · 1024)`: the paper's `μ` (TeX 1322) with
  `C_{4.7} = 1024`, the constant of `L2Update.l2_update`.
* `n0 p ε R L₀ M`: an explicit `n₀`; `n ≥ n₀` gives `ε n / 4 ≥ 1` (TeX 1324) and
  the inequality of TeX 1326 with `c_{4.7} = 1/2` (`sqrt_budget`, `budget`).
* `first_half_bound`: `(m choose r) (1024 μ)^r ≤ exp(-2 M n)` for
  `r = ⌈m/2⌉` (TeX 1369-1370).
* `final_bound`: `exp(-2 M n) + 2^m (√2 H)^{-1} (6 μ)^m ≤ exp(-M n)`
  (TeX 1457-1459); it holds for every `n ≥ 1`.
-/

namespace Tikhomirov.Refinement

noncomputable section

/-- The paper's `μ` (TeX 1322), with `C_{4.7} = 1024`. -/
def mu (M ε : ℝ) : ℝ := Real.exp (-(16 * M / ε)) / (24 * 1024)

theorem mu_pos (M ε : ℝ) : 0 < mu M ε :=
  div_pos (Real.exp_pos _) (by norm_num)

theorem exp_decay_le_one {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    Real.exp (-(16 * M / ε)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have h : 0 ≤ 16 * M / ε := div_nonneg (by linarith) hε.le
  linarith

theorem mu_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) : mu M ε ≤ 1 / (24 * 1024) :=
  div_le_div_of_nonneg_right (exp_decay_le_one hM hε) (by norm_num)

theorem mu_le_inv64 {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) : mu M ε ≤ 1 / 64 :=
  (mu_le hM hε).trans (by norm_num)

theorem mu_pow_four_lt_one {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) : mu M ε ^ 4 < 1 := by
  have h0 := mu_pos M ε
  have h2 : mu M ε ≤ 1 / 2 := (mu_le hM hε).trans (by norm_num)
  calc mu M ε ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ h0.le h2 4
    _ < 1 := by norm_num

/-- `exp(-16 M / ε)^k ≤ exp(-c M n)` as soon as `c ε n ≤ 16 k`. -/
theorem exp_decay_pow {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) {n k : ℕ} {c : ℝ}
    (hk : c * (ε * n) ≤ 16 * k) :
    Real.exp (-(16 * M / ε)) ^ k ≤ Real.exp (-(c * M * n)) := by
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  have e1 : (k : ℝ) * -(16 * M / ε) = -(M / ε * (16 * k)) := by ring
  have hε' : ε ≠ 0 := hε.ne'
  have e2 : c * M * n = M / ε * (c * (ε * n)) := by
    field_simp
  rw [e1, e2, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hk (div_nonneg hM hε.le)

/-- TeX 1369-1370: with `r ≥ m/2` and `m ≥ ε n / 4`,
`(m choose r) (C_{4.7} μ)^r ≤ exp(-2 M n)`. -/
theorem first_half_bound {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) {n m r : ℕ}
    (hm : ε * n / 4 ≤ m) (hr : m ≤ 2 * r) :
    (m.choose r : ℝ) * (1024 * mu M ε) ^ r ≤ Real.exp (-(2 * M * n)) := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(16 * M / ε)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hq : 1024 * mu M ε = E / 24 := by
    unfold mu
    rw [← hE]
    ring
  have hch : (m.choose r : ℝ) ≤ 4 ^ r := by
    have h1 : m.choose r ≤ 2 ^ m := Nat.choose_le_two_pow m r
    have h2 : (2 : ℕ) ^ m ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) hr
    have h3 : (2 : ℕ) ^ (2 * r) = 4 ^ r := by
      rw [pow_mul]
      norm_num
    have h4 : m.choose r ≤ 4 ^ r := by
      rw [← h3]
      exact h1.trans h2
    exact_mod_cast h4
  have hmr : (m : ℝ) ≤ 2 * r := by exact_mod_cast hr
  have hpow : E ^ r ≤ Real.exp (-(2 * M * n)) := by
    rw [hE]
    exact exp_decay_pow hM hε (by linarith)
  calc (m.choose r : ℝ) * (1024 * mu M ε) ^ r ≤ 4 ^ r * (E / 24) ^ r := by
        rw [hq]
        exact mul_le_mul_of_nonneg_right hch (pow_nonneg (by linarith) r)
    _ = (E / 6) ^ r := by
        rw [← mul_pow]
        congr 1
        ring
    _ ≤ E ^ r := pow_le_pow_left₀ (by linarith) (by linarith) r
    _ ≤ _ := hpow

/-- TeX 1457-1459: the final estimate, for a chain bound `q^m` per choice of
the starting point and of `(v_i)` with `2 q ≤ exp(-16 M / ε)`. Here
`H = L / (2 N √n)`, and `n ≥ 1` suffices. -/
theorem final_bound_of_le {M ε L : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hL : 16 ≤ L) {n N m : ℕ}
    (hn : 1 ≤ n) (hN1 : 1 ≤ N) (hN : N ≤ 2 ^ n) (hm : ε * n / 4 ≤ m) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : 2 * q ≤ Real.exp (-(16 * M / ε))) :
    Real.exp (-(2 * M * n)) +
        2 ^ m * (1 / (Real.sqrt 2 * (L / (2 * (N * Real.sqrt n))))) * q ^ m
      ≤ Real.exp (-(M * n)) := by
  have hM0 : 0 ≤ M := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt n := ⟨_, rfl⟩
  rw [← hs]
  have hs1 : 1 ≤ s := by
    rw [hs, Real.one_le_sqrt]
    exact hnR
  have hs0 : 0 < s := by linarith
  have hss : s * s = n := by
    rw [hs]
    exact Real.mul_self_sqrt (Nat.cast_nonneg n)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(16 * M / ε)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  -- the chain factor
  have hA : (2 : ℝ) ^ m * q ^ m ≤ Real.exp (-(4 * M * n)) := by
    have hqE : 2 * q ≤ E := by
      rw [hE]
      exact hq
    calc (2 : ℝ) ^ m * q ^ m = (2 * q) ^ m := by rw [mul_pow]
      _ ≤ E ^ m := pow_le_pow_left₀ (by linarith) hqE m
      _ ≤ _ := by
          rw [hE]
          exact exp_decay_pow hM0 hε (by linarith)
  -- the number of starting points
  have ha0 : 0 < (N : ℝ) * s := mul_pos (by linarith) hs0
  have hB : 1 / (Real.sqrt 2 * (L / (2 * ((N : ℝ) * s)))) ≤ (N : ℝ) * s / 8 := by
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.one_le_sqrt]
      norm_num
    have hN' : (N : ℝ) ≠ 0 := by linarith
    have hs' : s ≠ 0 := hs0.ne'
    have e : Real.sqrt 2 * (L / (2 * ((N : ℝ) * s))) * ((N : ℝ) * s) = Real.sqrt 2 * (L / 2) := by
      field_simp
    have h8 : (8 : ℝ) ≤ Real.sqrt 2 * (L / 2) := by
      calc (8 : ℝ) = 1 * 8 := by norm_num
        _ ≤ Real.sqrt 2 * (L / 2) := mul_le_mul h2 (by linarith) (by norm_num) (by linarith)
    have hθ : 8 / ((N : ℝ) * s) ≤ Real.sqrt 2 * (L / (2 * ((N : ℝ) * s))) := by
      rw [div_le_iff₀ ha0, e]
      exact h8
    have h := one_div_le_one_div_of_le (div_pos (by norm_num) ha0) hθ
    rwa [one_div_div] at h
  have hexp1 : (N : ℝ) ≤ Real.exp n := by
    have h1 : (N : ℝ) ≤ 2 ^ n := by exact_mod_cast hN
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1
      linarith
    have h3 : (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    have h4 : Real.exp 1 ^ n = Real.exp n := by
      rw [← Real.exp_natCast_mul, mul_one]
    linarith
  have hexp2 : s ≤ Real.exp n := by
    have h1 : s ≤ s * s := le_mul_of_one_le_left hs0.le hs1
    have h2 := Real.add_one_le_exp (n : ℝ)
    linarith
  have hC : (N : ℝ) * s / 8 ≤ Real.exp (n + n) / 8 := by
    rw [Real.exp_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hexp1 hexp2 hs0.le (Real.exp_pos _).le) (by norm_num)
  have hMn : (n : ℝ) ≤ M * n := le_mul_of_one_le_left (Nat.cast_nonneg n) hM
  have hT : 2 ^ m * (1 / (Real.sqrt 2 * (L / (2 * ((N : ℝ) * s))))) * q ^ m
      ≤ Real.exp (-(M * n)) / 8 := by
    have hpos : 0 ≤ (2 : ℝ) ^ m * q ^ m :=
      mul_nonneg (pow_nonneg (by norm_num) m) (pow_nonneg hq0 m)
    calc 2 ^ m * (1 / (Real.sqrt 2 * (L / (2 * ((N : ℝ) * s))))) * q ^ m
        = 1 / (Real.sqrt 2 * (L / (2 * ((N : ℝ) * s)))) * ((2 : ℝ) ^ m * q ^ m) := by
          ring
      _ ≤ Real.exp (n + n) / 8 * Real.exp (-(4 * M * n)) :=
          mul_le_mul (hB.trans hC) hA hpos (div_nonneg (Real.exp_pos _).le (by norm_num))
      _ = Real.exp (n + n + -(4 * M * n)) / 8 := by
          rw [Real.exp_add (n + n)]
          ring
      _ ≤ Real.exp (-(M * n)) / 8 :=
          div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hhalf : Real.exp (-(M * n)) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := Real.add_one_le_exp (M * n)
    linarith
  have hE2 : Real.exp (-(2 * M * n)) ≤ Real.exp (-(M * n)) / 2 := by
    have e : -(2 * M * n) = -(M * n) + -(M * n) := by ring
    rw [e, Real.exp_add]
    have := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos (-(M * n))).le
    linarith
  have hpos := Real.exp_pos (-(M * n))
  linarith

/-- TeX 1457-1459 with the chain bound `(6 μ)^m` that the formalization
proves. -/
theorem final_bound {M ε L : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hL : 16 ≤ L) {n N m : ℕ}
    (hn : 1 ≤ n) (hN1 : 1 ≤ N) (hN : N ≤ 2 ^ n) (hm : ε * n / 4 ≤ m) :
    Real.exp (-(2 * M * n)) +
        2 ^ m * (1 / (Real.sqrt 2 * (L / (2 * (N * Real.sqrt n))))) * (6 * mu M ε) ^ m
      ≤ Real.exp (-(M * n)) := by
  have hE0 := Real.exp_pos (-(16 * M / ε))
  have h12 : 2 * (6 * mu M ε) = Real.exp (-(16 * M / ε)) / 2048 := by
    unfold mu
    ring
  refine final_bound_of_le hM hε hL hn hN1 hN hm (mul_nonneg (by norm_num) (mu_pos M ε).le) ?_
  rw [h12]
  linarith

/-- TeX 1457-1459 exactly as printed, with `(12 μ)^m`: the right-hand side of
TeX 1457 is at most `exp(-M n)`. -/
theorem final_bound_twelve {M ε L : ℝ} (hM : 1 ≤ M) (hε : 0 < ε) (hL : 16 ≤ L) {n N m : ℕ}
    (hn : 1 ≤ n) (hN1 : 1 ≤ N) (hN : N ≤ 2 ^ n) (hm : ε * n / 4 ≤ m) :
    Real.exp (-(2 * M * n)) +
        2 ^ m * (1 / (Real.sqrt 2 * (L / (2 * (N * Real.sqrt n))))) * (12 * mu M ε) ^ m
      ≤ Real.exp (-(M * n)) := by
  have hE0 := Real.exp_pos (-(16 * M / ε))
  have h12 : 2 * (12 * mu M ε) = Real.exp (-(16 * M / ε)) / 1024 := by
    unfold mu
    ring
  refine final_bound_of_le hM hε hL hn hN1 hN hm (mul_nonneg (by norm_num) (mu_pos M ε).le) ?_
  rw [h12]
  linarith

/-! ## The choice of `n₀` -/

/-- `p (1 - p) μ⁶ R̃²`, the quantity multiplying `c_{4.7} ⌊ε n / 2⌋ / 2` in
TeX 1326. -/
def kap (p ε R M : ℝ) : ℝ := p * (1 - p) * mu M ε ^ 6 * R ^ 2

theorem kap_pos {p ε R M : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) : 0 < kap p ε R M := by
  unfold kap
  have h1 : 0 < 1 - p := by linarith
  exact mul_pos (mul_pos (mul_pos hp0 h1) (pow_pos (mu_pos M ε) 6)) (pow_pos hR 2)

/-- An explicit `n₀(p, ε, L₀, R̃, M)` for Proposition 4.10. -/
def n0 (p ε R L₀ M : ℝ) : ℕ :=
  ⌈4 / ε⌉₊ + ⌈(16 * L₀ / (ε * kap p ε R M)) ^ 2⌉₊ + 1

theorem n0_pos (p ε R L₀ M : ℝ) : 1 ≤ n0 p ε R L₀ M := by
  unfold n0
  omega

/-- TeX 1324: `ε n / 4 ≥ 1`. -/
theorem eps_mul_ge {p ε R L₀ M : ℝ} (hε : 0 < ε) {n : ℕ} (h : n0 p ε R L₀ M ≤ n) :
    4 ≤ ε * n := by
  have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((⌈4 / ε⌉₊ : ℕ) : ℝ) ≤ n := by
    have h3 : ⌈4 / ε⌉₊ ≤ n := by
      unfold n0 at h
      omega
    exact_mod_cast h3
  have h3 : 4 / ε ≤ n := h1.trans h2
  rw [div_le_iff₀ hε] at h3
  linarith

/-- TeX 1326 before taking the integer part: `L₀ √n < (ε n / 16) p (1-p) μ⁶ R̃²`. -/
theorem sqrt_budget {p ε R L₀ M : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hR : 0 < R)
    (hL₀ : 0 ≤ L₀) {n : ℕ} (h : n0 p ε R L₀ M ≤ n) :
    L₀ * Real.sqrt n < ε * n / 16 * kap p ε R M := by
  have hκ : 0 < kap p ε R M := kap_pos hp0 hp1 hR
  have hεκ : 0 < ε * kap p ε R M := mul_pos hε hκ
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 16 * L₀ / (ε * kap p ε R M) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact div_nonneg (by linarith) hεκ.le
  have h1 : A ^ 2 ≤ (⌈A ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((⌈A ^ 2⌉₊ : ℕ) : ℝ) + 1 ≤ n := by
    have h3 : ⌈A ^ 2⌉₊ + 1 ≤ n := by
      unfold n0 at h
      rw [← hA] at h
      omega
    exact_mod_cast h3
  have h3 : A < Real.sqrt n := by
    rw [Real.lt_sqrt hA0]
    linarith
  have h4 : 16 * L₀ < Real.sqrt n * (ε * kap p ε R M) := by
    have h3' := h3
    rw [hA, div_lt_iff₀ hεκ] at h3'
    exact h3'
  have hs : 0 < Real.sqrt n := lt_of_le_of_lt hA0 h3
  have h5 := mul_lt_mul_of_pos_right h4 hs
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have e : Real.sqrt n * (ε * kap p ε R M) * Real.sqrt n =
      ε * kap p ε R M * (Real.sqrt n * Real.sqrt n) := by ring
  rw [e, hsq] at h5
  linarith

/-- `m = ⌊ε n / 2⌋ ≥ ε n / 4` when `ε n ≥ 4`. -/
theorem floor_half_ge {ε : ℝ} {n : ℕ} (h : 4 ≤ ε * n) :
    ε * n / 4 ≤ (⌊ε * n / 2⌋₊ : ℝ) := by
  have := Nat.sub_one_lt_floor (ε * n / 2)
  linarith

/-- `2 ⌊ε n / 2⌋ ≤ ⌊ε n⌋`. -/
theorem two_floor_half_le {ε : ℝ} {n : ℕ} (h : 0 ≤ ε * n) :
    2 * ⌊ε * n / 2⌋₊ ≤ ⌊ε * n⌋₊ := by
  apply Nat.le_floor
  have := Nat.floor_le (show (0 : ℝ) ≤ ε * n / 2 by linarith)
  push_cast
  linarith

/-- TeX 1326 with `c_{4.7} = 1/2`:
`L₀ √n < c p (1-p) ⌊ε n / 2⌋ μ⁶ R̃² / 2`. -/
theorem floor_budget {p ε R L₀ M : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hR : 0 < R)
    (hL₀ : 0 ≤ L₀) {n : ℕ} (h : n0 p ε R L₀ M ≤ n) :
    L₀ * Real.sqrt n < (⌊ε * n / 2⌋₊ : ℝ) / 4 * kap p ε R M := by
  have h1 := sqrt_budget hp0 hp1 hε hR hL₀ h
  have h2 := floor_half_ge (eps_mul_ge hε h)
  have hκ : 0 < kap p ε R M := kap_pos hp0 hp1 hR
  have h3 := mul_le_mul_of_nonneg_right h2 hκ.le
  linarith

/-- TeX 1381-1388 in the form used: with `H = L / (2 N √n)`,
`R = R̃ / (N √n)` and the decrement `D = (1/2) p (1-p) μ⁶ R² N` of
Proposition 4.7, `2 H < (m / 2) D`. -/
theorem budget {p R L₀ L μ : ℝ} {n N m : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) (hL : L ≤ L₀)
    (h : L₀ * Real.sqrt n < (m : ℝ) / 4 * (p * (1 - p) * μ ^ 6 * R ^ 2)) :
    2 * (L / (2 * (N * Real.sqrt n))) <
      (m : ℝ) / 2 * (1 / 2 * p * (1 - p) * μ ^ 6 * (R / (N * Real.sqrt n)) ^ 2 * N) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt n := ⟨_, rfl⟩
  rw [← hs] at h ⊢
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.mpr (by linarith)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : 0 < (N : ℝ) * (s * s) := mul_pos hN0 (mul_pos hs0 hs0)
  have hN' : (N : ℝ) ≠ 0 := hN0.ne'
  have hs' : s ≠ 0 := hs0.ne'
  have e1 : 2 * (L / (2 * ((N : ℝ) * s))) = L * s / ((N : ℝ) * (s * s)) := by
    field_simp
  have e2 : (m : ℝ) / 2 * (1 / 2 * p * (1 - p) * μ ^ 6 * (R / ((N : ℝ) * s)) ^ 2 * N) =
      (m : ℝ) / 4 * (p * (1 - p) * μ ^ 6 * R ^ 2) / ((N : ℝ) * (s * s)) := by
    field_simp
    ring
  rw [e1, e2]
  refine div_lt_div_of_pos_right ?_ hd
  have h6 : L * s ≤ L₀ * s := mul_le_mul_of_nonneg_right hL hs0.le
  linarith

end

end Tikhomirov.Refinement
