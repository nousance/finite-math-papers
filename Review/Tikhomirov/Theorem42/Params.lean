module

public import Review.Tikhomirov.Defs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Proof of Theorem 4.2: the parameters (TeX 1472-1488, 1516-1519)

All the real-number bookkeeping of the proof of Theorem 4.2. Nothing here is
probabilistic.

Write `a = 1 - p + ε`, `b = 1 - p + ε/2` (so `1/2 < b < a < 1`) and
`ρ = p/√2 + 1 - p` (`rho`).

* `exists_pow_mul_le`: the number `q` of refinement steps, `ρ^q L₀ ≤ 16 R̃`
  (TeX 1475: "the smallest positive integer such that `ρ^q ≤ L⁻¹`"; any `q`
  with the displayed property serves).
* `exists_m`: the paper's `α ∈ [1/2, 1)` (TeX 1476-1477) is taken of the form
  `α = 1 - 1/m` with a natural number `m`. The paper's condition
  `a^{1-α} ≥ (b/a)^{1/4}` is, raised to the power `4m`, the condition
  `(b/a)^m ≤ a^4`, which involves natural powers only. The paper's
  `ℓ = ⌈α n⌉` is then `n - ⌊n/m⌋`, in Lean `n - n / m`.
* `exists_sq_le_pow`: the condition `n^{1/(2n)} ≤ (a/b)^{1/4}` of TeX 1482,
  raised to the power `4n`, is `n² ≤ (a/b)^n`; it holds for all large `n`.
* `pow_ell_le`: the claim "it can be checked that `b^ℓ ≤ a^n/√n`" (TeX 1487-1488).
* `block_fit`: with `ε̃ = (1-α)/(2q) = 1/(2mq)` (TeX 1478), `q` blocks of
  `⌊ε̃ n⌋` coordinates fit after the first `ℓ` coordinates.
* `Lseq`: the bounds `L_j = max(16 R̃, ρ^j L₀)` of the events `ℰ_j`
  (TeX 1510-1517).
* `succ_mul_exp_le`: `(q+1) exp(-2Mn) ≤ exp(-Mn)` for `n ≥ q` (TeX 1518-1519).
-/

namespace Tikhomirov.Theorem42

noncomputable section

/-! ## The factor `ρ = p/√2 + 1 - p` -/

/-- The factor `p/√2 + 1 - p` of Proposition 4.10. -/
def rho (p : ℝ) : ℝ := p / Real.sqrt 2 + 1 - p

theorem one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 :=
  (Real.lt_sqrt zero_le_one).mpr (by norm_num)

theorem rho_pos {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) : 0 < rho p := by
  have h : 0 ≤ p / Real.sqrt 2 := div_nonneg hp0.le (Real.sqrt_nonneg 2)
  unfold rho
  linarith

theorem rho_lt_one {p : ℝ} (hp0 : 0 < p) : rho p < 1 := by
  have h : p / Real.sqrt 2 < p := div_lt_self hp0 one_lt_sqrt_two
  unfold rho
  linarith

/-- The number of refinement steps: `ρ^q L ≤ c` for some `q ≥ 1`. -/
theorem exists_pow_mul_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (L : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ q : ℕ, 1 ≤ q ∧ ρ ^ q * L ≤ c := by
  rcases lt_or_ge 0 L with hL | hL
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hc hL) h1
    refine ⟨k + 1, Nat.le_add_left 1 k, ?_⟩
    have h2 : ρ ^ k * L < c := (lt_div_iff₀ hL).mp hk
    have h3 : 0 ≤ ρ ^ k * L := mul_nonneg (pow_nonneg h0 k) hL.le
    calc ρ ^ (k + 1) * L = ρ * (ρ ^ k * L) := by ring
      _ ≤ 1 * (ρ ^ k * L) := mul_le_mul_of_nonneg_right h1.le h3
      _ ≤ c := by rw [one_mul]; exact h2.le
  · exact ⟨1, le_rfl, (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 1) hL).trans hc.le⟩

/-! ## The bounds `L_j` -/

/-- `L_j = max(16 R̃, ρ^j L₀)` (TeX 1510-1515). -/
def Lseq (R ρ L₀ : ℝ) (j : ℕ) : ℝ := max (16 * R) (ρ ^ j * L₀)

theorem le_Lseq (R ρ L₀ : ℝ) (j : ℕ) : 16 * R ≤ Lseq R ρ L₀ j := le_max_left _ _

theorem Lseq_le {R ρ L₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 16 * R ≤ L₀) (hL0 : 0 ≤ L₀)
    (j : ℕ) : Lseq R ρ L₀ j ≤ L₀ := by
  refine max_le hL ?_
  calc ρ ^ j * L₀ ≤ 1 * L₀ := mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0 hρ1) hL0
    _ = L₀ := one_mul _

theorem Lseq_zero {R ρ L₀ : ℝ} (hL : 16 * R ≤ L₀) : Lseq R ρ L₀ 0 = L₀ := by
  unfold Lseq
  rw [pow_zero, one_mul]
  exact max_eq_right hL

theorem rho_mul_Lseq_le {R ρ L₀ : ℝ} (hρ1 : ρ ≤ 1) (hR : 0 ≤ R) (j : ℕ) :
    ρ * Lseq R ρ L₀ j ≤ Lseq R ρ L₀ (j + 1) := by
  unfold Lseq
  rcases le_total (16 * R) (ρ ^ j * L₀) with h | h
  · rw [max_eq_right h]
    calc ρ * (ρ ^ j * L₀) = ρ ^ (j + 1) * L₀ := by ring
      _ ≤ max (16 * R) (ρ ^ (j + 1) * L₀) := le_max_right _ _
  · rw [max_eq_left h]
    calc ρ * (16 * R) ≤ 1 * (16 * R) := mul_le_mul_of_nonneg_right hρ1 (by linarith)
      _ = 16 * R := one_mul _
      _ ≤ max (16 * R) (ρ ^ (j + 1) * L₀) := le_max_left _ _

theorem Lseq_eq {R ρ L₀ : ℝ} {q : ℕ} (h : ρ ^ q * L₀ ≤ 16 * R) : Lseq R ρ L₀ q = 16 * R :=
  max_eq_left h

/-! ## The number `m` (`α = 1 - 1/m`) and the condition on `n` -/

/-- A natural number `m`, as large as we please, with `1 - 1/m ≥ θ` and
`(b/a)^m ≤ a^4` (the paper's condition on `α = 1 - 1/m`, TeX 1476-1477). -/
theorem exists_m {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a) (hθ : θ < 1) (m₀ : ℕ) :
    ∃ m : ℕ, m₀ ≤ m ∧ 1 ≤ m ∧ θ ≤ 1 - 1 / (m : ℝ) ∧ (b / a) ^ m ≤ a ^ 4 := by
  have hr0 : 0 ≤ b / a := (div_pos hb ha).le
  have hr1 : b / a < 1 := (div_lt_one ha).mpr hba
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pow_pos ha 4) hr1
  obtain ⟨j, hj⟩ := exists_nat_ge (1 / (1 - θ))
  have hθ' : 0 < 1 - θ := by linarith
  refine ⟨max (max m₀ 1) (max k j), le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_, ?_⟩
  · have hjm : (j : ℝ) ≤ ((max (max m₀ 1) (max k j) : ℕ) : ℝ) := by
      exact_mod_cast le_trans (le_max_right k j) (le_max_right _ _)
    have hm1 : (1 : ℝ) ≤ ((max (max m₀ 1) (max k j) : ℕ) : ℝ) := by
      exact_mod_cast le_trans (le_max_right m₀ 1) (le_max_left _ _)
    generalize ((max (max m₀ 1) (max k j) : ℕ) : ℝ) = x at hjm hm1 ⊢
    have hx : 0 < x := by linarith
    have h1 : 1 / (1 - θ) ≤ x := hj.trans hjm
    have h2 : 1 ≤ x * (1 - θ) := (div_le_iff₀ hθ').mp h1
    have h3 : 1 / x ≤ 1 - θ := by
      rw [div_le_iff₀ hx]
      linarith
    linarith
  · exact (pow_le_pow_of_le_one hr0 hr1.le
      (le_trans (le_max_left k j) (le_max_right _ _))).trans hk.le

/-- The condition `n^{1/(2n)} ≤ (a/b)^{1/4}` of TeX 1482, in the form
`n² ≤ c^n` with `c = a/b > 1`, holds for all large `n`. -/
theorem exists_sq_le_pow {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ 2 ≤ c ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 hc
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 2 / c ^ n < 1 :=
    h.eventually_lt_const zero_lt_one
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp h1
  refine ⟨n₀, fun n hn => ?_⟩
  have h2 := hn₀ n hn
  have hpos : 0 < c ^ n := pow_pos (by linarith) n
  rw [div_lt_one hpos] at h2
  exact h2.le

/-- The inequality behind TeX 1487-1488, with natural exponents: if `ℓ + k = n`,
`m k ≤ n`, `2 k ≤ n`, `(b/a)^m ≤ a^4` and `n² ≤ (a/b)^n`, then `b^ℓ √n ≤ a^n`. -/
theorem pow_ell_mul_sqrt_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) {m n k ℓ : ℕ}
    (hmk : m * k ≤ n) (h2k : 2 * k ≤ n) (hℓ : ℓ + k = n)
    (hm4 : (b / a) ^ m ≤ a ^ 4) (hn2 : (n : ℝ) ^ 2 ≤ (a / b) ^ n) :
    b ^ ℓ * Real.sqrt n ≤ a ^ n := by
  have hr0 : 0 ≤ b / a := (div_pos hb ha).le
  have hr1 : b / a ≤ 1 := (div_le_one ha).mpr hba
  generalize hj : m * k = j at hmk
  obtain ⟨d, hd, hmd⟩ : ∃ d : ℕ, 4 * ℓ = n + d ∧ j ≤ d := ⟨4 * ℓ - n, by omega, by omega⟩
  have h1 : (b / a) ^ d ≤ a ^ (4 * k) :=
    calc (b / a) ^ d ≤ (b / a) ^ (m * k) := by
          rw [hj]
          exact pow_le_pow_of_le_one hr0 hr1 hmd
      _ = ((b / a) ^ m) ^ k := pow_mul _ _ _
      _ ≤ (a ^ 4) ^ k := pow_le_pow_left₀ (pow_nonneg hr0 m) hm4 k
      _ = a ^ (4 * k) := (pow_mul _ _ _).symm
  have h2 : b ^ d ≤ a ^ (4 * k) * a ^ d := by
    have hbd : b ^ d = (b / a) ^ d * a ^ d := by
      rw [div_pow, div_mul_cancel₀ _ (pow_pos ha d).ne']
    rw [hbd]
    exact mul_le_mul_of_nonneg_right h1 (pow_pos ha d).le
  have h3 : (n : ℝ) ^ 2 * b ^ n ≤ a ^ n := by
    rw [div_pow] at hn2
    exact (le_div_iff₀ (pow_pos hb n)).mp hn2
  have hsq : Real.sqrt n ^ 4 = (n : ℝ) ^ 2 := by
    have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    calc Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 := by ring
      _ = (n : ℝ) ^ 2 := by rw [hs]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * b ^ n :=
    mul_nonneg (sq_nonneg _) (pow_pos hb n).le
  have hexp : 4 * k + d + n = n * 4 := by omega
  have h4 : (b ^ ℓ * Real.sqrt n) ^ 4 ≤ (a ^ n) ^ 4 :=
    calc (b ^ ℓ * Real.sqrt n) ^ 4 = b ^ (4 * ℓ) * Real.sqrt n ^ 4 := by
          rw [mul_pow, ← pow_mul, mul_comm ℓ 4]
      _ = b ^ d * ((n : ℝ) ^ 2 * b ^ n) := by
          rw [hd, hsq, pow_add]
          ring
      _ ≤ (a ^ (4 * k) * a ^ d) * a ^ n :=
          mul_le_mul h2 h3 hn0 (mul_pos (pow_pos ha _) (pow_pos ha _)).le
      _ = (a ^ n) ^ 4 := by
          rw [← pow_add, ← pow_add, ← pow_mul, hexp]
  exact (pow_le_pow_iff_left₀ (mul_nonneg (pow_pos hb ℓ).le (Real.sqrt_nonneg _))
    (pow_pos ha n).le (by norm_num : (4 : ℕ) ≠ 0)).mp h4

/-- "It can be checked that `(1-p+ε/2)^ℓ ≤ (1-p+ε)^n/√n`" (TeX 1487-1488), with
`ℓ = n - ⌊n/m⌋ = ⌈(1 - 1/m) n⌉`. -/
theorem pow_ell_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) {m n : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hm4 : (b / a) ^ m ≤ a ^ 4) (hn2 : (n : ℝ) ^ 2 ≤ (a / b) ^ n) :
    b ^ (n - n / m) ≤ a ^ n / Real.sqrt n := by
  have hmk : m * (n / m) ≤ n := Nat.mul_div_le n m
  have h2k : 2 * (n / m) ≤ n := le_trans (Nat.mul_le_mul_right _ hm) hmk
  have hℓ : (n - n / m) + n / m = n := Nat.sub_add_cancel (Nat.div_le_self n m)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [le_div_iff₀ hs]
  exact pow_ell_mul_sqrt_le ha hb hba hmk h2k hℓ hm4 hn2

/-- `ℓ = n - ⌊n/m⌋ ≥ θ n` when `θ ≤ 1 - 1/m`. -/
theorem theta_mul_le_ell {θ : ℝ} {m : ℕ} (hθ : θ ≤ 1 - 1 / (m : ℝ)) (n : ℕ) :
    θ * n ≤ ((n - n / m : ℕ) : ℝ) := by
  have h1 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / m := Nat.cast_div_le
  rw [Nat.cast_sub (Nat.div_le_self n m)]
  have h2 : θ * n ≤ (1 - 1 / (m : ℝ)) * n := mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg n)
  have h3 : (1 - 1 / (m : ℝ)) * n = n - (n : ℝ) / m := by ring
  linarith

/-! ## The blocks: `ε̃ = 1/(2mq)` -/

theorem eps_pos {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) : 0 < 1 / (2 * (m : ℝ) * q) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  exact one_div_pos.mpr (mul_pos (mul_pos two_pos hm') hq')

theorem eps_lt_one {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) : 1 / (2 * (m : ℝ) * q) < 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ m * q := by nlinarith
  have hpos : (0 : ℝ) < 2 * (m : ℝ) * q := by nlinarith
  rw [div_lt_one hpos]
  nlinarith

/-- `q` blocks of `⌊ε̃ n⌋` coordinates, `ε̃ = 1/(2mq)`, fit into the last
`⌊n/m⌋` coordinates. -/
theorem block_fit {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (n : ℕ) :
    q * ⌊1 / (2 * (m : ℝ) * q) * n⌋₊ ≤ n / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hmq : (0 : ℝ) < 2 * (m : ℝ) * q := mul_pos (mul_pos two_pos hm') hq'
  have hnn : (0 : ℝ) ≤ 1 / (2 * (m : ℝ) * q) * n :=
    mul_nonneg (one_div_pos.mpr hmq).le (Nat.cast_nonneg n)
  have h1 : ((⌊1 / (2 * (m : ℝ) * q) * n⌋₊ : ℕ) : ℝ) ≤ 1 / (2 * (m : ℝ) * q) * n :=
    Nat.floor_le hnn
  generalize ⌊1 / (2 * (m : ℝ) * q) * n⌋₊ = r at h1
  have h2 : (r : ℝ) * (2 * (m : ℝ) * q) ≤ n := by
    rw [one_div, inv_mul_eq_div] at h1
    exact (le_div_iff₀ hmq).mp h1
  have h3 : r * (2 * m * q) ≤ n := by exact_mod_cast h2
  rw [Nat.le_div_iff_mul_le hm]
  have h4 : r * (2 * m * q) = 2 * (q * r * m) := by ring
  omega

/-! ## Numerical facts used with the rough decay and at the end -/

/-- `N ≤ a^{-n}` with `a ≥ 1/2` gives `N ≤ 2^n`. -/
theorem N_le_two_pow {a : ℝ} (ha : 1 / 2 ≤ a) {n N : ℕ} (hN : (N : ℝ) ≤ (a ^ n)⁻¹) :
    N ≤ 2 ^ n := by
  have h1 : ((1 : ℝ) / 2) ^ n ≤ a ^ n := pow_le_pow_left₀ (by norm_num) ha n
  have h2 : (a ^ n)⁻¹ ≤ (((1 : ℝ) / 2) ^ n)⁻¹ := inv_anti₀ (pow_pos (by norm_num) n) h1
  have h3 : (((1 : ℝ) / 2) ^ n)⁻¹ = 2 ^ n := by rw [one_div, inv_pow, inv_inv]
  have h4 : (N : ℝ) ≤ 2 ^ n := by
    rw [← h3]
    exact hN.trans h2
  exact_mod_cast h4

/-- TeX 1493: `b^ℓ ‖f‖_∞ ≤ L (N √n)^{-1}`. It uses `‖f‖_∞ ≤ 1`, `N ≤ a^{-n}`,
`b^ℓ ≤ a^n/√n` and `L ≥ 1`. -/
theorem rough_term_le {a b L₀ x : ℝ} {n N ℓ : ℕ} (ha : 0 < a) (hb : 0 ≤ b) (hx : x ≤ 1)
    (hL : 1 ≤ L₀) (hN1 : 1 ≤ N) (hn : 1 ≤ n) (hN : (N : ℝ) ≤ (a ^ n)⁻¹)
    (h : b ^ ℓ ≤ a ^ n / Real.sqrt n) : b ^ ℓ * x ≤ L₀ / (N * Real.sqrt n) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hpow : 0 < a ^ n := pow_pos ha n
  have h1 : (N : ℝ) * a ^ n ≤ 1 := by
    calc (N : ℝ) * a ^ n ≤ (a ^ n)⁻¹ * a ^ n := mul_le_mul_of_nonneg_right hN hpow.le
      _ = 1 := inv_mul_cancel₀ hpow.ne'
  have h2 : b ^ ℓ * x ≤ b ^ ℓ := by
    calc b ^ ℓ * x ≤ b ^ ℓ * 1 := mul_le_mul_of_nonneg_left hx (pow_nonneg hb ℓ)
      _ = b ^ ℓ := mul_one _
  refine h2.trans (h.trans ?_)
  rw [div_le_div_iff₀ hs (mul_pos hN0 hs)]
  calc a ^ n * (N * Real.sqrt n) = (N * a ^ n) * Real.sqrt n := by ring
    _ ≤ 1 * Real.sqrt n := mul_le_mul_of_nonneg_right h1 hs.le
    _ ≤ L₀ * Real.sqrt n := mul_le_mul_of_nonneg_right hL hs.le

/-- TeX 1518-1519: `(q+1) exp(-2Mn) ≤ exp(-Mn)` as soon as `n ≥ q` (`M ≥ 1`). -/
theorem succ_mul_exp_le {M : ℝ} (hM : 1 ≤ M) {q n : ℕ} (hqn : q ≤ n) :
    ((q : ℝ) + 1) * Real.exp (-(2 * M * n)) ≤ Real.exp (-(M * n)) := by
  have hq : (q : ℝ) ≤ n := by exact_mod_cast hqn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h0 : (n : ℝ) ≤ M * n := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) hn0]
  have h1 : (q : ℝ) + 1 ≤ Real.exp (M * n) := by
    have := Real.add_one_le_exp (M * n)
    linarith
  have h2 : Real.exp (-(2 * M * n)) = Real.exp (-(M * n)) * Real.exp (-(M * n)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (M * n) * Real.exp (-(M * n)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos := Real.exp_pos (-(M * n))
  calc ((q : ℝ) + 1) * Real.exp (-(2 * M * n))
      = (((q : ℝ) + 1) * Real.exp (-(M * n))) * Real.exp (-(M * n)) := by rw [h2]; ring
    _ ≤ (Real.exp (M * n) * Real.exp (-(M * n))) * Real.exp (-(M * n)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hpos.le) hpos.le
    _ = Real.exp (-(M * n)) := by rw [h3, one_mul]

end

end Tikhomirov.Theorem42
