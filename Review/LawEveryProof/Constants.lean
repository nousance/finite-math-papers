module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Small coranks: choice of the constants

The structure `Scale` collects the numbers of "Choice of the constants" for one size `n` and one corank `k`,
together with the inequalities (1) to (9) in the form in which the later modules use them. All exponents but the
last are natural numbers. `exists_scale` proves that these numbers exist for all large `n` and all `1 ≤ k ≤ ρ n`.

The numbers are not literally those of the paper. The base `b_L` and the function `U_0` are bounded by one number
`dip`, the length `T` is a multiple of `L`, and `ρ` is one quotient instead of a minimum of seven terms.
-/

noncomputable section
namespace FiniteMath.LawEvery.Small
open Filter

/-- An upper bound below one for a character sum at a frequency that is not too close to zero. The number `η`
comes from the probabilities of two letters. -/
def dip (η : ℝ) (q L : ℕ) : ℝ := 1 - η * (1 / (2 * (q : ℝ) ^ (L + 1))) ^ 2

lemma dip_lt_one {η : ℝ} (hη : 0 < η) {q : ℕ} (hq : 2 ≤ q) (L : ℕ) : dip η q L < 1 := by
  have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  unfold dip
  exact sub_lt_self _ (by positivity)

lemma dip_pos {η : ℝ} (hη' : η ≤ 1) {q : ℕ} (hq : 2 ≤ q) (L : ℕ) : 0 < dip η q L := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ (L + 1) := one_le_pow₀ hq1
  have h2 : 1 / (2 * (q : ℝ) ^ (L + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  unfold dip
  nlinarith

/-- The numbers for one size `n` and one corank `k`. Here `p` is the largest probability of a letter, `e` is the
paper's `e_0`, and `1 + 2 * e` is `1 + θ`. The blocks have `n - k - 2 * m`, `m` and `m` positions. -/
structure Scale (q : ℕ) (p η δ τ : ℝ) (n k : ℕ) where
  (m J j L T A C H : ℕ)
  e : ℝ
  hk : 1 ≤ k
  hsize : k + 2 * m ≤ n
  hL : 1 ≤ L
  hLJ : L ≤ J
  hJ : J * k ≤ n
  he : 0 < e
  he' : e ≤ 1 / 2
  pivots : (k : ℝ) ≤ τ / 2 * n
  many : (H : ℝ) + 1 ≤ τ / 8 * m
  many' : q ^ (L * k) ≤ 2 ^ H
  first : 2 * (q : ℝ) ^ j * p ^ (n - k - 2 * m) * (q : ℝ) ^ (J * k) ≤ (q : ℝ) ^ (C * k)
  last : 2 * (q : ℝ) ^ j * p ^ m * (q : ℝ) ^ (C * k) ≤ e
  tails : (q : ℝ) ^ (J * k) * ((2 / (q : ℝ) ^ (C * k)) ^ j +
    (2 * (1 / (q : ℝ) ^ (A * k)) ^ 2 * ((q : ℝ) ^ (C * k)) ^ 2 / e ^ 3) ^ j) ≤ 1 / (q : ℝ) ^ (20 * (n * k))
  low : ∀ h : ℕ, τ / 8 * m ≤ h → dip η q L ^ h ≤ 1 / (q : ℝ) ^ (A * k)
  grid : (q : ℝ) ^ L * dip η q L ^ T ≤ 1
  moment : A * k * T + 10 * n ≤ (L - 1) * m
  total : 2 * (n : ℝ) ^ k * (1 / (q : ℝ) ^ (17 * (n * k)) +
    (k + 1) * (J + 1 : ℝ) ^ k * (1 + 2 * e) ^ n / (q : ℝ) ^ (J * k * k)) ≤ p ^ ((1 - 4 * δ) * n * k)

/-- Both powers in (6), once `c * j` is at least `22 n`. -/
private lemma tails_le {q n k J j c E : ℕ} {e : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : 1 ≤ k) (hJ : J * k ≤ n)
    (he : 0 < e) (hE : 1 / e ^ 3 ≤ (q : ℝ) ^ E) (hc : 22 * n ≤ c * j) :
    (q : ℝ) ^ (J * k) * ((2 / (q : ℝ) ^ ((c + 1) * k)) ^ j +
      (2 * (1 / (q : ℝ) ^ ((2 * (c + 1) + E) * k)) ^ 2 * ((q : ℝ) ^ ((c + 1) * k)) ^ 2 / e ^ 3) ^ j) ≤
      1 / (q : ℝ) ^ (20 * (n * k)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have h1 : 2 / (q : ℝ) ^ ((c + 1) * k) ≤ 1 / (q : ℝ) ^ (c * k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ (q : ℝ) ^ 1 * (q : ℝ) ^ (c * k) := by rw [pow_one]; gcongr
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hq1 (by nlinarith)
  have h2 : 2 * (1 / (q : ℝ) ^ ((2 * (c + 1) + E) * k)) ^ 2 * ((q : ℝ) ^ ((c + 1) * k)) ^ 2 / e ^ 3 ≤
      1 / (q : ℝ) ^ (c * k) := by
    calc
      _ = 2 * ((q : ℝ) ^ ((c + 1) * k)) ^ 2 * (1 / e ^ 3) / ((q : ℝ) ^ ((2 * (c + 1) + E) * k)) ^ 2 := by
        field_simp
      _ ≤ (q : ℝ) ^ 1 * ((q : ℝ) ^ ((c + 1) * k)) ^ 2 * (q : ℝ) ^ E /
          ((q : ℝ) ^ ((2 * (c + 1) + E) * k)) ^ 2 := by
        rw [pow_one]
        gcongr
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul, ← pow_mul, ← pow_add,
          ← pow_add, ← pow_add]
        apply pow_le_pow_right₀ hq1
        nlinarith [Nat.le_mul_of_pos_right E hk, Nat.le_mul_of_pos_right c hk]
  have hpow : (1 / (q : ℝ) ^ (c * k)) ^ j ≤ 1 / (q : ℝ) ^ (22 * (n * k)) := by
    rw [div_pow, one_pow, ← pow_mul]
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_right₀ hq1
    nlinarith [Nat.mul_le_mul_right k hc]
  have h3 := (pow_le_pow_left₀ (by positivity) h1 j).trans hpow
  have h4 := (pow_le_pow_left₀ (by positivity) h2 j).trans hpow
  calc
    _ ≤ (q : ℝ) ^ (J * k) * (1 / (q : ℝ) ^ (22 * (n * k)) + 1 / (q : ℝ) ^ (22 * (n * k))) := by gcongr
    _ = (q : ℝ) ^ (J * k) * 2 / (q : ℝ) ^ (22 * (n * k)) := by ring
    _ ≤ (q : ℝ) ^ n * (q : ℝ) ^ 1 / (q : ℝ) ^ (22 * (n * k)) := by
      rw [pow_one]
      gcongr
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add]
      apply pow_le_pow_right₀ hq1
      have := Nat.le_mul_of_pos_right n hk
      omega

/-- The counting factors in (9), as in the proof for fair bits. -/
private lemma counting_le {n k J : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hJ : J ≤ n) :
    4 * (n : ℝ) ^ k * ((k + 1) * (J + 1 : ℝ) ^ k) ≤ (16 * (n : ℝ) ^ 3) ^ k := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hJ' : (J : ℝ) ≤ n := by exact_mod_cast hJ
  have hh : 4 * (k + 1 : ℝ) ≤ (8 * (n : ℝ)) ^ k := by
    refine (by linarith : 4 * (k + 1 : ℝ) ≤ 8 * (n : ℝ)).trans ?_
    exact le_self_pow₀ (by linarith) (Nat.ne_of_gt hk)
  calc
    _ = 4 * (k + 1 : ℝ) * (n : ℝ) ^ k * (J + 1 : ℝ) ^ k := by ring
    _ ≤ (8 * (n : ℝ)) ^ k * (n : ℝ) ^ k * (2 * (n : ℝ)) ^ k := by
      have h : (J + 1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
      gcongr
    _ = _ := by rw [← mul_pow, ← mul_pow]; ring_nf

/-- The last inequality (9). The number `κ` is `log_q (1/p)`. -/
private lemma total_le {q n k J : ℕ} {p κ δ e : ℝ} (hq : 2 ≤ q) (hp : 0 < p) (hp1 : p < 1)
    (hκ : 0 < κ) (hqp : (q : ℝ) = p ^ (-(1 / κ))) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hJ : J * k ≤ n)
    (he : 0 < e) (hθ : 1 + 2 * e ≤ p ^ (-δ)) (hpoly : 16 * (n : ℝ) ^ 3 ≤ (p ^ (-δ)) ^ n)
    (hlow : (1 - δ) * κ * n - k ≤ (J : ℝ) * k) (hkδ : (k : ℝ) ≤ δ * κ * n) :
    2 * (n : ℝ) ^ k * (1 / (q : ℝ) ^ (17 * (n * k)) +
      (k + 1) * (J + 1 : ℝ) ^ k * (1 + 2 * e) ^ n / (q : ℝ) ^ (J * k * k)) ≤ p ^ ((1 - 4 * δ) * n * k) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJn : J ≤ n := (Nat.le_mul_of_pos_right J hk).trans hJ
  have hbase : 1 ≤ p ^ (-δ) := by linarith
  have hsmall : 1 / (q : ℝ) ^ (17 * (n * k)) ≤
      (k + 1) * (J + 1 : ℝ) ^ k * (1 + 2 * e) ^ n / (q : ℝ) ^ (J * k * k) := by
    apply div_le_div₀ (by positivity) _ (by positivity)
    · apply pow_le_pow_right₀ hq1
      nlinarith [Nat.mul_le_mul_right k hJ]
    · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
        (one_le_pow₀ (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]))) (one_le_pow₀ (by linarith))
  have hqJ : 1 / (q : ℝ) ^ (J * k * k) ≤ p ^ ((1 - 2 * δ) * n * k) := by
    rw [hqp, ← Real.rpow_mul_natCast hp.le, one_div, ← Real.rpow_neg hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp hp1.le
    have h1 : (1 - 2 * δ) * κ * n ≤ (J : ℝ) * k := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hk0.le
    push_cast
    rw [show -(-(1 / κ) * ((J : ℝ) * k * k)) = (J : ℝ) * k * k / κ by ring, le_div_iff₀ hκ]
    linarith
  calc
    _ ≤ 2 * (n : ℝ) ^ k * (2 * ((k + 1) * (J + 1 : ℝ) ^ k * (1 + 2 * e) ^ n / (q : ℝ) ^ (J * k * k))) := by
      gcongr
      linarith
    _ = 4 * (n : ℝ) ^ k * ((k + 1) * (J + 1 : ℝ) ^ k) * (1 + 2 * e) ^ n * (1 / (q : ℝ) ^ (J * k * k)) := by ring
    _ ≤ ((p ^ (-δ)) ^ n) ^ k * (p ^ (-δ)) ^ n * p ^ ((1 - 2 * δ) * n * k) := by
      gcongr
      exact (counting_le hn hk hkn hJn).trans (pow_le_pow_left₀ (by positivity) hpoly k)
    _ ≤ ((p ^ (-δ)) ^ n) ^ k * ((p ^ (-δ)) ^ n) ^ k * p ^ ((1 - 2 * δ) * n * k) := by
      gcongr
      exact le_self_pow₀ (one_le_pow₀ hbase) (Nat.ne_of_gt hk)
    _ = _ := by
      rw [← pow_mul, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 1
      push_cast
      ring

/-- For all large `n` and all `1 ≤ k ≤ ρ n` the numbers exist. The hypothesis `1 / q ≤ p` holds since there are at
most `q` letters. -/
theorem exists_scale {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hpq : 1 / (q : ℝ) ≤ p)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) {δ τ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hτ : 0 < τ)
    (hτ' : τ ≤ 1 / 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ ρ * n →
      Nonempty (Scale q p η δ τ n k) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos hq1
  have hlp : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp).mpr hp1)
  -- the number `κ`
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = Real.log (1 / p) / Real.log q := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκdef, div_le_one hlq]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hp]
    rw [div_le_iff₀ hq0] at hpq
    linarith
  have hpκ : p = (q : ℝ) ^ (-κ) := by
    rw [Real.rpow_def_of_pos hq0, hκdef, mul_neg, mul_div_cancel₀ _ hlq.ne', one_div, Real.log_inv, neg_neg,
      Real.exp_log hp]
  have hqp : (q : ℝ) = p ^ (-(1 / κ)) := by
    rw [hpκ, ← Real.rpow_mul hq0.le, neg_mul_neg, mul_one_div_cancel hκ.ne', Real.rpow_one]
  have hpow (i : ℕ) : p ^ i = (q : ℝ) ^ (-(κ * i)) := by
    rw [← neg_mul, Real.rpow_mul_natCast hq0.le, ← hpκ]
  -- numbers that are fixed before `n` and `k`
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (176 / δ)
  rw [div_le_iff₀ hδ] at hL₀
  obtain ⟨c, hc⟩ := exists_nat_ge (1408 / (κ * δ))
  rw [div_le_iff₀ (by positivity)] at hc
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = min (1 / 2) (δ * Real.log (1 / p) / 2) := ⟨_, rfl⟩
  have he : 0 < e := by rw [hedef]; exact lt_min (by norm_num) (by positivity)
  have he2 : e ≤ 1 / 2 := by rw [hedef]; exact min_le_left _ _
  have heδ : 2 * e ≤ δ * Real.log (1 / p) := by
    have : e ≤ δ * Real.log (1 / p) / 2 := by rw [hedef]; exact min_le_right _ _
    linarith
  have hθ : 1 + 2 * e ≤ p ^ (-δ) := by
    rw [Real.rpow_def_of_pos hp]
    rw [one_div, Real.log_inv] at heδ
    calc
      _ ≤ 2 * e + 1 := by linarith
      _ ≤ Real.exp (2 * e) := Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt (1 / e ^ 3) hq1
  have hBe : 1 / e ≤ (q : ℝ) ^ B := by
    refine le_trans ?_ hB.le
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : e * e ≤ 1) he.le]
  let L := L₀ + 1
  obtain ⟨S, hS⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / q) (dip_lt_one hη hq L)
  have hd0 := (dip_pos hη' hq L).le
  have hd1 := (dip_lt_one hη hq L).le
  let A := 2 * (c + 1) + B
  let T := S * L
  let K := A * T + A * S + q * L + (c + 1) + L + 1
  have hK : (0 : ℝ) < K := by
    have : 0 < K := Nat.succ_pos _
    exact_mod_cast this
  have hK' (i : ℕ) (hi : i ≤ K) {n k : ℕ} (hkn : (k : ℝ) ≤ κ * τ * δ / (128 * K) * n) :
      (i : ℝ) * k ≤ κ * τ * δ / 128 * n := by
    calc
      (i : ℝ) * k ≤ K * (κ * τ * δ / (128 * K) * n) :=
        mul_le_mul (by exact_mod_cast hi) hkn (Nat.cast_nonneg _) hK.le
      _ = _ := by field_simp
  -- the size from which on everything holds
  have hpoly : ∀ᶠ n : ℕ in atTop, 16 * (n : ℝ) ^ 3 ≤ (p ^ (-δ)) ^ n := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 3
      (Real.one_lt_rpow_of_pos_of_lt_one_of_neg hp hp1 (by linarith : -δ < 0))
    filter_upwards [h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 16)] with n hn
    have ht := (div_le_iff₀ (by positivity : 0 < (p ^ (-δ)) ^ n)).mp hn
    linarith only [ht]
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hpoly.and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((64 * (B + 2)) / (κ * τ * δ))))
  refine ⟨κ * τ * δ / (128 * K), by positivity, n₀, ?_⟩
  intro n hn k hk hkn
  obtain ⟨hpoly, hnbig⟩ := hn₀ n hn
  rw [div_le_iff₀ (by positivity)] at hnbig
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = κ * τ * δ * n := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hXbig : 64 * ((B : ℝ) + 2) ≤ X := by rw [hXdef]; linarith
  have hK'' (i : ℕ) (hi : i ≤ K) : (i : ℝ) * k ≤ X / 128 := by
    refine (hK' i hi hkn).trans_eq ?_
    rw [hXdef]; ring
  have hXκ : X ≤ κ * δ * n / 2 := by
    rw [hXdef]
    have := mul_le_mul_of_nonneg_right hτ' (by positivity : 0 ≤ κ * δ * n)
    linarith
  have hXτ : X ≤ τ * δ * n := by
    rw [hXdef]
    have := mul_le_mul_of_nonneg_right hκ1 (by positivity : 0 ≤ τ * δ * n)
    linarith
  have hτδ : τ * δ * n ≤ δ * n / 2 := by
    have := mul_le_mul_of_nonneg_right hτ' (by positivity : 0 ≤ δ * n)
    linarith
  have hτδ' : τ * δ * n ≤ τ * n / 8 := by
    have := mul_le_mul_of_nonneg_right hδ' (by positivity : 0 ≤ τ * n)
    linarith
  have hκδ' : κ * δ * n ≤ κ * n / 8 := by
    have := mul_le_mul_of_nonneg_right hδ' (by positivity : 0 ≤ κ * n)
    linarith
  have hκn0 : 0 ≤ κ * n := by positivity
  have hδn : δ * n ≤ n / 8 := by
    have := mul_le_mul_of_nonneg_right hδ' hn0
    linarith
  have hκδ : κ * δ * n ≤ δ * n := by
    have := mul_le_mul_of_nonneg_right hκ1 (by positivity : 0 ≤ δ * n)
    linarith
  have hkX : (k : ℝ) ≤ X / 128 := by
    have := hK'' 1 (by omega)
    simpa using this
  -- the middle block
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌊δ / 8 * n⌋₊ := ⟨_, rfl⟩
  have hm : (m : ℝ) ≤ δ / 8 * n := by rw [hmdef]; exact Nat.floor_le (by positivity)
  have hm' : δ / 16 * n ≤ m := by
    have h : δ / 8 * n < (m : ℝ) + 1 := by rw [hmdef]; exact Nat.lt_floor_add_one _
    linarith
  have hκm : κ * (δ / 16 * n) ≤ κ * m := mul_le_mul_of_nonneg_left hm' hκ.le
  have hκm' : κ * m ≤ κ * (δ / 8 * n) := mul_le_mul_of_nonneg_left hm hκ.le
  have hτm : X / 128 ≤ τ / 8 * m := by
    have := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ τ / 8)
    linarith
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = ⌊κ * m / 2⌋₊ := ⟨_, rfl⟩
  have hj : (j : ℝ) ≤ κ * m / 2 := by rw [hjdef]; exact Nat.floor_le (by positivity)
  have hj' : κ * δ / 64 * n ≤ j := by
    have h : κ * m / 2 < (j : ℝ) + 1 := by rw [hjdef]; exact Nat.lt_floor_add_one _
    linarith
  -- the precision
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = ⌊(1 - δ) * κ * n / k⌋₊ := ⟨_, rfl⟩
  have hδ1 : 0 ≤ 1 - δ := by linarith
  have hJ : (J : ℝ) * k ≤ (1 - δ) * κ * n := by
    rw [← le_div_iff₀ hk0, hJdef]
    exact Nat.floor_le (by positivity)
  have hJ' : (1 - δ) * κ * n - k ≤ (J : ℝ) * k := by
    have h : (1 - δ) * κ * n / k < (J : ℝ) + 1 := by rw [hJdef]; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hk0] at h
    linarith
  have hJn : (J : ℝ) * k ≤ n := by
    have h1 : 0 ≤ δ * κ * n := by positivity
    have h2 := mul_le_mul_of_nonneg_right hκ1 hn0
    linarith
  have hLJ : L ≤ J := by
    rw [hJdef]
    apply Nat.le_floor
    rw [le_div_iff₀ hk0]
    have := hK'' L (by omega)
    linarith
  have hkδ : (k : ℝ) ≤ δ * κ * n := by linarith
  have hkδ' : (k : ℝ) ≤ δ * n / 4 := by linarith
  have hsize : k + 2 * m ≤ n := by
    have : (k : ℝ) + 2 * m ≤ n := by linarith
    exact_mod_cast this
  have hkn' : k ≤ n := by omega
  have hn1 : 1 ≤ n := hk.trans hkn'
  have hJn' : J * k ≤ n := by exact_mod_cast hJn
  have hC := hK'' (c + 1) (by omega)
  push_cast at hC
  have hrpow (i : ℕ) : (q : ℝ) ^ i = (q : ℝ) ^ (i : ℝ) := (Real.rpow_natCast _ _).symm
  have h2q : (2 : ℝ) ≤ (q : ℝ) ^ (1 : ℝ) := by rwa [Real.rpow_one]
  refine ⟨{
    m := m, J := J, j := j, L := L, T := T, A := A, C := c + 1, H := q * L * k, e := e
    hk := hk, hsize := hsize, hL := Nat.succ_pos _, hLJ := hLJ, hJ := hJn', he := he, he' := he2
    pivots := ?_, many := ?_, many' := ?_, first := ?_, last := ?_
    tails := ?_, low := ?_, grid := ?_, moment := ?_, total := ?_ }⟩
  · linarith
  · have := hK'' (q * L + 1) (by omega)
    push_cast at this ⊢
    linarith
  · rw [mul_assoc, pow_mul 2 q]
    exact Nat.pow_le_pow_left q.lt_two_pow_self.le _
  · -- (4)
    calc
      _ ≤ (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (j : ℝ) * (q : ℝ) ^ (-(κ * ((n - k - 2 * m : ℕ) : ℝ))) *
          (q : ℝ) ^ ((J * k : ℕ) : ℝ) := by
        rw [hpow, hrpow j, hrpow (J * k)]
        gcongr
      _ = (q : ℝ) ^ (1 + (j : ℝ) + -(κ * ((n - k - 2 * m : ℕ) : ℝ)) + ((J * k : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
      _ ≤ _ := by
        rw [hrpow]
        apply Real.rpow_le_rpow_of_exponent_le hq1.le
        rw [Nat.cast_sub (by omega), Nat.cast_sub hkn']
        push_cast
        have hκk := mul_le_mul_of_nonneg_right hκ1 hk0.le
        have hck := mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hk0.le
        linarith
  · -- (5)
    have hE : (q : ℝ) ^ (-(B : ℝ)) ≤ e := by
      rw [Real.rpow_neg hq0.le, Real.rpow_natCast]
      rw [div_le_iff₀ he] at hBe
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    refine le_trans ?_ hE
    calc
      _ ≤ (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (j : ℝ) * (q : ℝ) ^ (-(κ * (m : ℝ))) *
          (q : ℝ) ^ (((c + 1) * k : ℕ) : ℝ) := by
        rw [hpow, hrpow j, hrpow ((c + 1) * k)]
        gcongr
      _ = (q : ℝ) ^ (1 + (j : ℝ) + -(κ * (m : ℝ)) + (((c + 1) * k : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hq1.le
        push_cast
        linarith
  · -- (6)
    apply tails_le hq hn1 hk hJn' he hB.le
    have h1 : (22 : ℝ) * n ≤ c * j := by
      calc
        (22 : ℝ) * n = 1408 * n / 64 := by ring
        _ ≤ c * (κ * δ) * n / 64 := by gcongr
        _ = c * (κ * δ / 64 * n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg c)
    exact_mod_cast h1
  · -- (7)
    intro h hh
    have h1 := hK'' (A * S) (by omega)
    push_cast at h1
    have h2 : S * (A * k) ≤ h := by
      have : ((S * (A * k) : ℕ) : ℝ) ≤ h := by push_cast; linarith
      exact_mod_cast this
    calc
      _ ≤ dip η q L ^ (S * (A * k)) := pow_le_pow_of_le_one hd0 hd1 h2
      _ ≤ (1 / (q : ℝ)) ^ (A * k) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg hd0 _) hS.le _
      _ = _ := by rw [div_pow, one_pow]
  · -- the length of the moment
    calc
      _ ≤ (q : ℝ) ^ L * (1 / (q : ℝ)) ^ L := by
        have : dip η q L ^ T ≤ (1 / (q : ℝ)) ^ L := by
          change dip η q L ^ (S * L) ≤ _
          rw [pow_mul]
          exact pow_le_pow_left₀ (pow_nonneg hd0 _) hS.le _
        gcongr
      _ = 1 := by rw [← mul_pow, mul_one_div_cancel hq0.ne', one_pow]
  · -- (8)
    have h1 := hK'' (A * T) (by omega)
    push_cast at h1
    have h2 : (11 : ℝ) * n ≤ L₀ * m := by
      calc
        (11 : ℝ) * n = 176 * n / 16 := by ring
        _ ≤ L₀ * δ * n / 16 := by gcongr
        _ = L₀ * (δ / 16 * n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg _)
    have h3 : ((A * k * T + 10 * n : ℕ) : ℝ) ≤ ((L - 1) * m : ℕ) := by
      change _ ≤ (((L₀ + 1 - 1) * m : ℕ) : ℝ)
      rw [Nat.add_sub_cancel]
      push_cast
      have h4 := mul_le_mul_of_nonneg_right hτ' (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      have h5 : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
      linarith
    exact_mod_cast h3
  · -- (9)
    exact total_le hq hp hp1 hκ hqp hn1 hk hkn' hJn' he hθ hpoly hJ' hkδ

end FiniteMath.LawEvery.Small
