module

public import Review.Tikhomirov.Prob
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The test function of the proof of Corollary 4.3

The proof of Corollary 4.3 (TeX 621-666) applies Theorem 4.2 to the function
`f(t) = 2^{-|t|/√n} / m₀` on `ℤ`, `m₀ = ∑_{t ∈ ℤ} 2^{-|t|/√n}` (TeX 625-627).
Here:

* `ratio n = 2^{-1/√n}`, `kernel n t = (ratio n)^{|t|}` (a natural power;
  `kernel_eq_rpow` is the paper's expression `2^{-|t|/√n}`), `mass n = m₀`,
  `testFun n = kernel n / mass n`;
* `mass_eq`: `m₀ = (1 + r)/(1 - r)` with `r = ratio n`, and `mass_le`:
  `m₀ ≤ 4 √n` for `n ≥ 1` (from `1 - 2^{-1/√n} ≥ 1/(2√n)`, `one_sub_ratio_ge`,
  which is Bernoulli's inequality);
* `isL1Density_testFun`: `f ≥ 0`, `f ∈ ℓ₁(ℤ)`, `‖f‖₁ = 1` (TeX 628);
* `logLipschitz_testFun`: `log₂ f` is `n^{-1/2}`-Lipschitz (TeX 628), and
  `logLipschitz_mono`: the notion is monotone in the constant;
* `testFun_ge`: `f(t) ≥ (1/16)/√n` for `|t| ≤ √n + 1` (TeX 645, with the
  universal constant `c = 1/16`);
* `testFun_le`: `f ≤ 1/m₀` (boundedness, needed for the supremum norm).

All of this is for `n ≥ 1`. For `n = 0` the Lean expressions are
`ratio 0 = 1`, `kernel 0 = 1`, which is not summable; nothing is claimed.
-/

namespace Tikhomirov.Corollary43

open Finset

noncomputable section

/-- "`log₂ f` is `η`-Lipschitz" is monotone in `η`. -/
theorem logLipschitz_mono {η η' : ℝ} {f : ℤ → ℝ} (h : LogLipschitz η f) (hη : η ≤ η') :
    LogLipschitz η' f :=
  ⟨h.1, fun t => (h.2 t).trans hη⟩

/-- The ratio `r = 2^{-1/√n}` of the two-sided geometric sequence `2^{-|t|/√n}`. -/
def ratio (n : ℕ) : ℝ := (2 : ℝ) ^ (-(1 / Real.sqrt n))

theorem ratio_pos (n : ℕ) : 0 < ratio n :=
  Real.rpow_pos_of_pos two_pos _

theorem one_le_sqrt_cast {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Real.sqrt n :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hn)

theorem sqrt_cast_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.sqrt n :=
  lt_of_lt_of_le one_pos (one_le_sqrt_cast hn)

theorem ratio_lt_one {n : ℕ} (hn : 1 ≤ n) : ratio n < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_neg_of_pos (one_div_pos.mpr (sqrt_cast_pos hn)))

/-- `2^{-1/√n}` raised to the power `√n` is `1/2`. -/
theorem ratio_rpow_sqrt {n : ℕ} (hn : 1 ≤ n) : ratio n ^ Real.sqrt n = 1 / 2 := by
  have hs := sqrt_cast_pos hn
  have he : -(1 / Real.sqrt n) * Real.sqrt n = -1 := by
    rw [neg_mul, one_div_mul_cancel hs.ne']
  rw [ratio, ← Real.rpow_mul two_pos.le, he, Real.rpow_neg_one]
  norm_num

/-- `1 - 2^{-1/√n} ≥ 1/(2√n)` for `n ≥ 1`, by Bernoulli's inequality
`1 + √n (r - 1) ≤ r^{√n} = 1/2`. -/
theorem one_sub_ratio_ge {n : ℕ} (hn : 1 ≤ n) : 1 / (2 * Real.sqrt n) ≤ 1 - ratio n := by
  have hs1 := one_le_sqrt_cast hn
  have hs0 := sqrt_cast_pos hn
  have hB := one_add_mul_self_le_rpow_one_add (s := ratio n - 1)
    (by linarith [ratio_pos n]) hs1
  rw [add_sub_cancel, ratio_rpow_sqrt hn] at hB
  rw [div_le_iff₀ (mul_pos two_pos hs0)]
  nlinarith [hB]

/-- The unnormalized test function `2^{-|t|/√n}`, as the natural power
`(2^{-1/√n})^{|t|}`. -/
def kernel (n : ℕ) (t : ℤ) : ℝ := ratio n ^ t.natAbs

/-- `kernel n t` is the paper's `2^{-|t|/√n}` (TeX 626). -/
theorem kernel_eq_rpow (n : ℕ) (t : ℤ) :
    kernel n t = (2 : ℝ) ^ (-|(t : ℝ)| / Real.sqrt n) := by
  unfold kernel ratio
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, Nat.cast_natAbs, Int.cast_abs]
  congr 1
  ring

theorem kernel_pos (n : ℕ) (t : ℤ) : 0 < kernel n t :=
  pow_pos (ratio_pos n) _

theorem kernel_le_one {n : ℕ} (hn : 1 ≤ n) (t : ℤ) : kernel n t ≤ 1 :=
  pow_le_one₀ (ratio_pos n).le (ratio_lt_one hn).le

/-- The two-sided geometric series: `∑_{t ∈ ℤ} r^{|t|} = (1 + r)/(1 - r)`. -/
theorem hasSum_kernel {n : ℕ} (hn : 1 ≤ n) :
    HasSum (kernel n) ((1 + ratio n) / (1 - ratio n)) := by
  have hr0 := (ratio_pos n).le
  have hr1 := ratio_lt_one hn
  have h1 : HasSum (fun k : ℕ => kernel n (k : ℤ)) (1 - ratio n)⁻¹ := by
    have h := hasSum_geometric_of_lt_one hr0 hr1
    have e : (fun k : ℕ => kernel n (k : ℤ)) = fun k : ℕ => ratio n ^ k := by
      funext k
      simp [kernel]
    rw [e]
    exact h
  have h2 : HasSum (fun k : ℕ => kernel n (-((k : ℤ) + 1))) (ratio n * (1 - ratio n)⁻¹) := by
    have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (ratio n)
    have e : (fun k : ℕ => kernel n (-((k : ℤ) + 1))) = fun k : ℕ => ratio n * ratio n ^ k := by
      funext k
      have hk : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
      rw [kernel, hk, pow_succ']
    rw [e]
    exact h
  have h := HasSum.of_nat_of_neg_add_one h1 h2
  have e : (1 - ratio n)⁻¹ + ratio n * (1 - ratio n)⁻¹ = (1 + ratio n) / (1 - ratio n) := by
    rw [div_eq_mul_inv]
    ring
  rw [e] at h
  exact h

/-- The normalizing constant `m₀ = ∑_{t ∈ ℤ} 2^{-|t|/√n}` (TeX 627). -/
def mass (n : ℕ) : ℝ := ∑' t : ℤ, kernel n t

theorem mass_eq {n : ℕ} (hn : 1 ≤ n) : mass n = (1 + ratio n) / (1 - ratio n) :=
  (hasSum_kernel hn).tsum_eq

theorem mass_pos {n : ℕ} (hn : 1 ≤ n) : 0 < mass n := by
  rw [mass_eq hn]
  have h0 := ratio_pos n
  have h1 := ratio_lt_one hn
  exact div_pos (by linarith) (by linarith)

/-- `m₀ ≤ 4 √n` for `n ≥ 1`. -/
theorem mass_le {n : ℕ} (hn : 1 ≤ n) : mass n ≤ 4 * Real.sqrt n := by
  have h0 := ratio_pos n
  have h1 := ratio_lt_one hn
  have hs := sqrt_cast_pos hn
  have hge := one_sub_ratio_ge hn
  rw [div_le_iff₀ (mul_pos two_pos hs)] at hge
  rw [mass_eq hn, div_le_iff₀ (by linarith)]
  nlinarith [hge]

/-- The test function `f(t) = 2^{-|t|/√n} / m₀` of TeX 625-627. -/
def testFun (n : ℕ) (t : ℤ) : ℝ := kernel n t / mass n

theorem testFun_pos {n : ℕ} (hn : 1 ≤ n) (t : ℤ) : 0 < testFun n t :=
  div_pos (kernel_pos n t) (mass_pos hn)

theorem testFun_nonneg {n : ℕ} (hn : 1 ≤ n) (t : ℤ) : 0 ≤ testFun n t :=
  (testFun_pos hn t).le

/-- `f ≤ 1/m₀`: the test function is bounded. -/
theorem testFun_le {n : ℕ} (hn : 1 ≤ n) (t : ℤ) : testFun n t ≤ 1 / mass n :=
  div_le_div_of_nonneg_right (kernel_le_one hn t) (mass_pos hn).le

/-- TeX 628: the test function is non-negative, in `ℓ₁(ℤ)`, with `‖f‖₁ = 1`. -/
theorem isL1Density_testFun {n : ℕ} (hn : 1 ≤ n) : IsL1Density (testFun n) := by
  refine ⟨testFun_nonneg hn, (hasSum_kernel hn).summable.div_const (mass n), ?_⟩
  have h : ∑' t : ℤ, testFun n t = (∑' t : ℤ, kernel n t) / mass n := tsum_div_const
  rw [h]
  exact div_self (mass_pos hn).ne'

theorem logb_ratio (n : ℕ) : Real.logb 2 (ratio n) = -(1 / Real.sqrt n) :=
  Real.logb_rpow two_pos (by norm_num)

/-- `log₂ f(t) = -|t|/√n - log₂ m₀`. -/
theorem logb_testFun {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    Real.logb 2 (testFun n t) =
      (t.natAbs : ℝ) * -(1 / Real.sqrt n) - Real.logb 2 (mass n) := by
  rw [testFun, Real.logb_div (kernel_pos n t).ne' (mass_pos hn).ne', kernel, Real.logb_pow,
    logb_ratio]

theorem abs_natAbs_sub_natAbs_succ (t : ℤ) : |(t.natAbs : ℝ) - ((t + 1).natAbs : ℝ)| ≤ 1 := by
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
  have e : (t : ℝ) - ((t + 1 : ℤ) : ℝ) = -1 := by
    rw [Int.cast_add, Int.cast_one]
    ring
  rw [e, abs_neg, abs_one]

/-- TeX 628: `log₂ f` is `n^{-1/2}`-Lipschitz. -/
theorem logLipschitz_testFun {n : ℕ} (hn : 1 ≤ n) :
    LogLipschitz (1 / Real.sqrt n) (testFun n) := by
  refine ⟨testFun_pos hn, fun t => ?_⟩
  have hs := sqrt_cast_pos hn
  rw [logb_testFun hn, logb_testFun hn]
  have e : (t.natAbs : ℝ) * -(1 / Real.sqrt n) - Real.logb 2 (mass n) -
      (((t + 1).natAbs : ℝ) * -(1 / Real.sqrt n) - Real.logb 2 (mass n)) =
      -(((t.natAbs : ℝ) - ((t + 1).natAbs : ℝ)) * (1 / Real.sqrt n)) := by
    ring
  rw [e, abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hs)]
  exact mul_le_of_le_one_left (one_div_pos.mpr hs).le (abs_natAbs_sub_natAbs_succ t)

/-- `log₂ f` is `η`-Lipschitz as soon as `n ≥ 1/η²` (TeX 622, 628-629). -/
theorem logLipschitz_testFun_of_le {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η)
    (h : 1 / η ^ 2 ≤ n) : LogLipschitz η (testFun n) := by
  refine logLipschitz_mono (logLipschitz_testFun hn) ?_
  have h1 : 1 / η ≤ Real.sqrt n := by
    rw [Real.le_sqrt' (one_div_pos.mpr hη), div_pow, one_pow]
    exact h
  exact (one_div_le (sqrt_cast_pos hn) hη).mpr h1

theorem two_rpow_neg_two : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
  rw [Real.rpow_neg two_pos.le, Real.rpow_two]
  norm_num

/-- `2^{-|t|/√n} ≥ 1/4` for `|t| ≤ √n + 1`, `n ≥ 1`. -/
theorem kernel_ge {n : ℕ} (hn : 1 ≤ n) (t : ℤ) (ht : |(t : ℝ)| ≤ Real.sqrt n + 1) :
    1 / 4 ≤ kernel n t := by
  have hs1 := one_le_sqrt_cast hn
  have hs0 := sqrt_cast_pos hn
  rw [kernel_eq_rpow, ← two_rpow_neg_two]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [le_div_iff₀ hs0]
  linarith

/-- TeX 645: `f(t) ≥ (c/√n) 1_{[-√n-1, √n+1]}(t)` with `c = 1/16`, for `n ≥ 1`. -/
theorem testFun_ge {n : ℕ} (hn : 1 ≤ n) (t : ℤ) (ht : |(t : ℝ)| ≤ Real.sqrt n + 1) :
    1 / (16 * Real.sqrt n) ≤ testFun n t := by
  have hs0 := sqrt_cast_pos hn
  have hm0 := mass_pos hn
  have hm := mass_le hn
  have hk := kernel_ge hn t ht
  rw [testFun, div_le_div_iff₀ (mul_pos (by norm_num) hs0) hm0]
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) hs0.le, hm]

end

end Tikhomirov.Corollary43
