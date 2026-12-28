module

public import Review.Tikhomirov.Prob
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# The numerical part of the proof of Proposition 3.6

The end of the proof of Proposition 3.6 (TeX 503-511) says: "by choosing
`ε̃ = ε̃(ε)` sufficiently small, we can guarantee that the right hand side of
the above inequality is less than `C (L+γ)/γ (1-p+ε/2)^{n-1} + 2^{-n}` for
every `n ≥ 2`", and then that this is at most `(1-p+ε)^n` for large `n`. This
file makes both steps explicit. Write `q = 1 - p ∈ [1/2, 1]`, `ε̃ = τ²` and
`G ≥ 1` for the constant in the cardinality of the net (the net has at most
`C(n, k) (G/τ)^k` points, `k = ⌊τ² n⌋`).

* `main_term_le`: for `τ ∈ (0, 1]` and `n ≥ 1`,
  `C(n,k) (G/τ)^k (e/τ²)^{τ²(n-1)} q^{(n-1)(1-τ²)} ≤ 2 qⁿ exp(n τ (G + 8))`.
  Every factor is bounded by an exponential: `C(n,k) ≤ τ^{-2k} e^{τ² n}`
  (`choose_le_inv_pow_mul_exp`, from `C(n,k) ≤ n^k/k!` and `x^k/k! ≤ e^x`),
  `1/τ ≤ e^{1/τ}`, `G ≤ e^G`, `k ≤ τ² n`, and `q^{-τ²(n-1)} ≤ e^{τ² n}`
  because `q ≥ 1/2 ≥ e^{-1}`.
* `total_le`: if `n ≥ 6 W / ε` then
  `2^{-n} + W · 2 qⁿ e^{n ε/4} ≤ (q + ε)ⁿ`, from `e^{ε/4} ≤ 1 + ε/2`,
  `q (1 + ε/2) ≤ q + ε/2`, `(q + ε/2)(1 + ε/3) ≤ q + ε` and Bernoulli's
  inequality.

With `τ (G + 8) = ε/4` the two combine to the bound of Proposition 3.6.
-/

namespace Tikhomirov.Compressible

noncomputable section

theorem self_le_exp (x : ℝ) : x ≤ Real.exp x := by
  have h := Real.add_one_le_exp x
  linarith

/-- `C(n, k) ≤ δ^{-k} e^{δ n}` for every `δ > 0`. -/
theorem choose_le_inv_pow_mul_exp {n k : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (n.choose k : ℝ) ≤ (1 / δ) ^ k * Real.exp (δ * n) := by
  have h2 : (δ * (n : ℝ)) ^ k / (k.factorial : ℝ) ≤ Real.exp (δ * n) :=
    Real.pow_div_factorial_le_exp (δ * (n : ℝ)) (mul_nonneg hδ.le (Nat.cast_nonneg n)) k
  have h3 : 1 / δ * (δ * (n : ℝ)) = n := by
    rw [← mul_assoc, one_div, inv_mul_cancel₀ hδ.ne', one_mul]
  have h4 : (0 : ℝ) ≤ (1 / δ) ^ k := pow_nonneg (by positivity) k
  calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
    _ = (1 / δ) ^ k * ((δ * (n : ℝ)) ^ k / (k.factorial : ℝ)) := by
        rw [← mul_div_assoc, ← mul_pow, h3]
    _ ≤ (1 / δ) ^ k * Real.exp (δ * n) := mul_le_mul_of_nonneg_left h2 h4

/-- If `0 ≤ a ≤ e^b`, `b ≥ 0` and `k ≤ y` then `a^k ≤ e^{b y}`. -/
theorem pow_le_exp_mul {a b y : ℝ} {k : ℕ} (ha : 0 ≤ a) (hab : a ≤ Real.exp b) (hb : 0 ≤ b)
    (hk : (k : ℝ) ≤ y) : a ^ k ≤ Real.exp (b * y) := by
  calc a ^ k ≤ Real.exp b ^ k := pow_le_pow_left₀ ha hab k
    _ = Real.exp (k * b) := (Real.exp_natCast_mul k b).symm
    _ ≤ Real.exp (b * y) := Real.exp_le_exp.mpr (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hk hb)

/-- If `0 ≤ a ≤ e^b`, `b ≥ 0` and `0 ≤ y ≤ z` then `a^y ≤ e^{b z}` (real
exponent). -/
theorem rpow_le_exp_mul {a b y z : ℝ} (ha : 0 ≤ a) (hab : a ≤ Real.exp b) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hyz : y ≤ z) : a ^ y ≤ Real.exp (b * z) := by
  calc a ^ y ≤ Real.exp b ^ y := Real.rpow_le_rpow ha hab hy
    _ = Real.exp (b * y) := (Real.exp_mul b y).symm
    _ ≤ Real.exp (b * z) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyz hb)

/-- `q^{(n-1)(1-δ)} ≤ 2 qⁿ e^{δ n}` for `q ≥ 1/2`, `δ ≥ 0`, `n ≥ 1`. -/
theorem rpow_main_le {q : ℝ} (hq : 1 / 2 ≤ q) {δ : ℝ} (hδ0 : 0 ≤ δ) (n : ℕ) (hn : 1 ≤ n) :
    q ^ (((n : ℝ) - 1) * (1 - δ)) ≤ 2 * q ^ n * Real.exp (δ * n) := by
  have hq0 : 0 < q := by linarith
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hb : 0 ≤ δ * ((n : ℝ) - 1) := mul_nonneg hδ0 hn1
  have hexp : Real.exp (-1) ≤ q := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp 1
      linarith
    have h : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2
    linarith
  have h1 : Real.exp (-(δ * ((n : ℝ) - 1))) ≤ q ^ (δ * ((n : ℝ) - 1)) := by
    calc Real.exp (-(δ * ((n : ℝ) - 1))) = Real.exp (-1) ^ (δ * ((n : ℝ) - 1)) := by
          rw [← Real.exp_mul]
          congr 1
          ring
      _ ≤ q ^ (δ * ((n : ℝ) - 1)) := Real.rpow_le_rpow (Real.exp_pos _).le hexp hb
  have hpos : 0 < q ^ (δ * ((n : ℝ) - 1)) := Real.rpow_pos_of_pos hq0 _
  have h2 : (q ^ (δ * ((n : ℝ) - 1)))⁻¹ ≤ Real.exp (δ * n) := by
    calc (q ^ (δ * ((n : ℝ) - 1)))⁻¹ ≤ (Real.exp (-(δ * ((n : ℝ) - 1))))⁻¹ :=
          inv_anti₀ (Real.exp_pos _) h1
      _ = Real.exp (δ * ((n : ℝ) - 1)) := by rw [← Real.exp_neg, neg_neg]
      _ ≤ Real.exp (δ * n) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hδ0)
  have h3 : q⁻¹ ≤ 2 := by
    have h : q⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq
    have e : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    linarith
  have e : ((n : ℝ) - 1) * (1 - δ) = (n : ℝ) - 1 - δ * ((n : ℝ) - 1) := by ring
  rw [e, Real.rpow_sub hq0, Real.rpow_sub hq0, Real.rpow_natCast, Real.rpow_one]
  calc q ^ n / q / q ^ (δ * ((n : ℝ) - 1))
      = q ^ n * q⁻¹ * (q ^ (δ * ((n : ℝ) - 1)))⁻¹ := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
    _ ≤ q ^ n * 2 * Real.exp (δ * n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 (pow_nonneg hq0.le n)) h2
          (inv_nonneg.mpr hpos.le) (mul_nonneg (pow_nonneg hq0.le n) (by norm_num))
    _ = 2 * q ^ n * Real.exp (δ * n) := by ring

/-- **The main term.** For `q ≥ 1/2`, `τ ∈ (0, 1]`, `G ≥ 1`, `n ≥ 1` and
`k = ⌊τ² n⌋`:
`C(n,k) (G/τ)^k (e/τ²)^{τ²(n-1)} q^{(n-1)(1-τ²)} ≤ 2 qⁿ exp(n τ (G + 8))`. -/
theorem main_term_le {q τ G : ℝ} (hq : 1 / 2 ≤ q) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hG : 1 ≤ G)
    (n : ℕ) (hn : 1 ≤ n) :
    (n.choose ⌊τ ^ 2 * n⌋₊ : ℝ) * (G / τ) ^ ⌊τ ^ 2 * n⌋₊ *
        ((Real.exp 1 / τ ^ 2) ^ (τ ^ 2 * ((n : ℝ) - 1)) *
          q ^ (((n : ℝ) - 1) * (1 - τ ^ 2)))
      ≤ 2 * q ^ n * Real.exp (n * (τ * (G + 8))) := by
  have hq0 : 0 < q := by linarith
  have hG0 : 0 < G := by linarith
  have hδ : 0 < τ ^ 2 := by positivity
  have hδn : 0 ≤ τ ^ 2 * (n : ℝ) := by positivity
  have hk : ((⌊τ ^ 2 * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ τ ^ 2 * n := Nat.floor_le hδn
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hinv : 1 / τ ≤ Real.exp (1 / τ) := self_le_exp _
  have hinv0 : (0 : ℝ) ≤ 1 / τ := by positivity
  have hinv2 : 1 / τ ^ 2 ≤ Real.exp (2 / τ) := by
    calc 1 / τ ^ 2 = (1 / τ) ^ 2 := by rw [one_div_pow]
      _ ≤ Real.exp (1 / τ) ^ 2 := pow_le_pow_left₀ hinv0 hinv 2
      _ = Real.exp (2 / τ) := by
          rw [sq, ← Real.exp_add]
          congr 1
          ring
  have h20 : (0 : ℝ) ≤ 2 / τ := by positivity
  -- the binomial coefficient
  have h1 : (n.choose ⌊τ ^ 2 * (n : ℝ)⌋₊ : ℝ)
      ≤ Real.exp (2 / τ * (τ ^ 2 * n)) * Real.exp (τ ^ 2 * n) :=
    (choose_le_inv_pow_mul_exp hδ).trans
      (mul_le_mul_of_nonneg_right (pow_le_exp_mul (by positivity) hinv2 h20 hk)
        (Real.exp_pos _).le)
  -- the cardinality of the net of sparse vectors
  have h2 : (G / τ) ^ ⌊τ ^ 2 * (n : ℝ)⌋₊ ≤ Real.exp ((G + 1 / τ) * (τ ^ 2 * n)) := by
    refine pow_le_exp_mul (by positivity) ?_ (by positivity) hk
    rw [Real.exp_add, div_eq_mul_one_div G τ]
    exact mul_le_mul (self_le_exp G) hinv hinv0 (Real.exp_pos _).le
  -- the factor `(e/ε̃)^{ε̃(n-1)}` of Lemma 3.5
  have h3 : (Real.exp 1 / τ ^ 2) ^ (τ ^ 2 * ((n : ℝ) - 1))
      ≤ Real.exp ((1 + 2 / τ) * (τ ^ 2 * n)) := by
    refine rpow_le_exp_mul (by positivity) ?_ (by positivity) (mul_nonneg hδ.le hn1)
      (mul_le_mul_of_nonneg_left (by linarith) hδ.le)
    rw [Real.exp_add, div_eq_mul_one_div (Real.exp 1) (τ ^ 2)]
    exact mul_le_mul_of_nonneg_left hinv2 (Real.exp_pos _).le
  -- the factor `(1-p)^{(n-1)(1-ε̃)}` of Lemma 3.5
  have h4 : q ^ (((n : ℝ) - 1) * (1 - τ ^ 2)) ≤ 2 * q ^ n * Real.exp (τ ^ 2 * n) :=
    rpow_main_le hq hδ.le n hn
  have hA2 : 0 ≤ (G / τ) ^ ⌊τ ^ 2 * (n : ℝ)⌋₊ := pow_nonneg (by positivity) _
  have hA3 : 0 ≤ (Real.exp 1 / τ ^ 2) ^ (τ ^ 2 * ((n : ℝ) - 1)) :=
    Real.rpow_nonneg (by positivity) _
  have hA4 : 0 ≤ q ^ (((n : ℝ) - 1) * (1 - τ ^ 2)) := Real.rpow_nonneg hq0.le _
  have h12 := mul_le_mul h1 h2 hA2
    (mul_nonneg (Real.exp_pos (2 / τ * (τ ^ 2 * n))).le (Real.exp_pos (τ ^ 2 * n)).le)
  have h34 := mul_le_mul h3 h4 hA4 (Real.exp_pos ((1 + 2 / τ) * (τ ^ 2 * n))).le
  have h := mul_le_mul h12 h34 (mul_nonneg hA3 hA4)
    (mul_nonneg
      (mul_nonneg (Real.exp_pos (2 / τ * (τ ^ 2 * n))).le (Real.exp_pos (τ ^ 2 * n)).le)
      (Real.exp_pos ((G + 1 / τ) * (τ ^ 2 * n))).le)
  refine h.trans ?_
  have hE : 2 / τ * (τ ^ 2 * n) + τ ^ 2 * n + (G + 1 / τ) * (τ ^ 2 * n)
        + (1 + 2 / τ) * (τ ^ 2 * n) + τ ^ 2 * n
      ≤ n * (τ * (G + 8)) := by
    have ht : 1 / τ * τ ^ 2 = τ := by
      rw [sq, ← mul_assoc, one_div, inv_mul_cancel₀ hτ.ne', one_mul]
    have e : 2 / τ * (τ ^ 2 * n) + τ ^ 2 * n + (G + 1 / τ) * (τ ^ 2 * n)
          + (1 + 2 / τ) * (τ ^ 2 * n) + τ ^ 2 * n
        = n * (5 * (1 / τ * τ ^ 2) + 3 * τ ^ 2 + G * τ ^ 2) := by ring
    rw [e, ht]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    have hsq : τ ^ 2 ≤ τ := by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ1)]
    have hGsq : G * τ ^ 2 ≤ G * τ := mul_le_mul_of_nonneg_left hsq hG0.le
    linarith
  calc Real.exp (2 / τ * (τ ^ 2 * n)) * Real.exp (τ ^ 2 * n)
          * Real.exp ((G + 1 / τ) * (τ ^ 2 * n))
        * (Real.exp ((1 + 2 / τ) * (τ ^ 2 * n)) * (2 * q ^ n * Real.exp (τ ^ 2 * n)))
      = 2 * q ^ n * Real.exp (2 / τ * (τ ^ 2 * n) + τ ^ 2 * n + (G + 1 / τ) * (τ ^ 2 * n)
          + (1 + 2 / τ) * (τ ^ 2 * n) + τ ^ 2 * n) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ 2 * q ^ n * Real.exp (n * (τ * (G + 8))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE)
          (mul_nonneg (by norm_num) (pow_nonneg hq0.le n))

/-- `e^{ε/4} ≤ 1 + ε/2` for `ε ∈ [0, 1]`. -/
theorem exp_quarter_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : Real.exp (ε / 4) ≤ 1 + ε / 2 := by
  have habs : |ε / 4| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

/-- **The final comparison.** For `q ∈ [1/2, 1]`, `ε ∈ (0, 1]`, `W ≥ 0` and
`n ≥ 6 W / ε`: `2^{-n} + W · 2 qⁿ e^{n ε/4} ≤ (q + ε)ⁿ`. -/
theorem total_le {q ε W : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hW : 0 ≤ W) {n : ℕ} (hn : 6 * W / ε ≤ n) :
    (1 / 2 : ℝ) ^ n + W * (2 * q ^ n * Real.exp (n * (ε / 4))) ≤ (q + ε) ^ n := by
  have hq0 : 0 < q := by linarith
  have hb0 : 0 ≤ q + ε / 2 := by linarith
  have hb : (1 + ε / 3) * (q + ε / 2) ≤ q + ε := by
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hq1), mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  have hbern : 1 + (n : ℝ) * (ε / 3) ≤ (1 + ε / 3) ^ n :=
    one_add_mul_le_pow (by linarith) n
  have hW2 : 1 + 2 * W ≤ 1 + (n : ℝ) * (ε / 3) := by
    have h : 6 * W ≤ n * ε := by rwa [div_le_iff₀ hε] at hn
    linarith
  have hA : 0 ≤ (q + ε / 2) ^ n := pow_nonneg hb0 n
  have h1 : (1 / 2 : ℝ) ^ n ≤ (q + ε / 2) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by linarith) n
  have h2 : q ^ n * Real.exp (n * (ε / 4)) ≤ (q + ε / 2) ^ n := by
    rw [Real.exp_natCast_mul, ← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg hq0.le (Real.exp_pos _).le) ?_ n
    calc q * Real.exp (ε / 4) ≤ q * (1 + ε / 2) :=
          mul_le_mul_of_nonneg_left (exp_quarter_le hε.le hε1) hq0.le
      _ ≤ q + ε / 2 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hq1)]
  have h3 : W * (2 * q ^ n * Real.exp (n * (ε / 4))) ≤ W * (2 * (q + ε / 2) ^ n) := by
    refine mul_le_mul_of_nonneg_left ?_ hW
    linarith
  calc (1 / 2 : ℝ) ^ n + W * (2 * q ^ n * Real.exp (n * (ε / 4)))
      ≤ (q + ε / 2) ^ n + W * (2 * (q + ε / 2) ^ n) := add_le_add h1 h3
    _ = (1 + 2 * W) * (q + ε / 2) ^ n := by ring
    _ ≤ (1 + (n : ℝ) * (ε / 3)) * (q + ε / 2) ^ n := mul_le_mul_of_nonneg_right hW2 hA
    _ ≤ (1 + ε / 3) ^ n * (q + ε / 2) ^ n := mul_le_mul_of_nonneg_right hbern hA
    _ = ((1 + ε / 3) * (q + ε / 2)) ^ n := (mul_pow _ _ _).symm
    _ ≤ (q + ε) ^ n :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hb0) hb n

end

end Tikhomirov.Compressible
