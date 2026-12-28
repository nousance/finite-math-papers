module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Proof of Theorem A: the real-number bookkeeping

Inequalities between real numbers used in the assembly of Theorem A
(TeX 1919-2109). No probability and no linear algebra.

* `exists_poly_mul_pow_le`: for `0 < a < b` and any `B`, eventually
  `B (n+1)² aⁿ ≤ bⁿ` ("for all sufficiently large `n`", TeX 2095, 2107).
* `dyadic_cases`: a number `a ≤ T₀` is at most `T₀/2^{J+1}` or lies in one of
  the dyadic intervals `[T₀/2^{j+1}, T₀/2^j]`, `j ≤ J` (TeX 1955-1958, 1978).
* `exists_level`: the last dyadic level, an integer `J ≤ m` with
  `2^J ≤ a^{-m} < 2^{J+1}` (the paper's `⌊-n log₂(1-p+ε)⌋`, TeX 1978, 1982).
* `card_bound_le`: `N ≤ ν/T` at the levels `j ≤ J` is at most
  `(ν/K) B X` when `2^J ≤ X`, `√m ≤ B` (the bound for `N` needed to apply
  Corollary 4.3; see `Main.lean` on TeX 1982-1985, 2076-2080).
* `level_term_le`: the computation of TeX 2082-2094,
  `C₅₄^m e^{-Mm} (K N)^m (G L T)^{m-1} ≤ 2^{-m}/(G L T₀)` when
  `e^M ≥ 4 C₅₄ K ν G L` (the choice of `M`, TeX 1986-1988).
* `assemble`: the final sum (TeX 2098-2106).
* `div_sqrt_le_half`, `one_div_cast_le`: the two explicit restrictions on `n`
  (`√n ≥ 2K/ν`, TeX 1921; `δ ≥ 1/n`, TeX 1862).
-/

namespace Tikhomirov.TheoremA

noncomputable section

/-- Exponential growth beats a quadratic factor: for `0 < a < b` and any real
`B`, `B (n+1)² aⁿ ≤ bⁿ` for all large `n`. -/
theorem exists_poly_mul_pow_le {a b : ℝ} (ha : 0 < a) (hab : a < b) (B : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → B * ((n : ℝ) + 1) ^ 2 * a ^ n ≤ b ^ n := by
  have hb : 0 < b := ha.trans hab
  have hr : 1 < b / a := (one_lt_div ha).mpr hab
  have hc : (0 : ℝ) < 1 / (4 * (|B| + 1)) := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hc))
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hrpos : 0 < (b / a) ^ n := pow_pos (div_pos hb ha) n
  have h1 : (n : ℝ) ^ 2 < 1 / (4 * (|B| + 1)) * (b / a) ^ n := by
    have h := hn₀ n hn0
    rwa [div_lt_iff₀ hrpos] at h
  have hapos : 0 < a ^ n := pow_pos ha n
  have hba : (b / a) ^ n * a ^ n = b ^ n := by
    rw [← mul_pow, div_mul_cancel₀ _ ha.ne']
  have h2 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (show (0 : ℝ) ≤ 3 * n + 1 by linarith)]
  have hB1 : (0 : ℝ) < 4 * (|B| + 1) := by positivity
  have h4 : 4 * (|B| + 1) * (n : ℝ) ^ 2 ≤ (b / a) ^ n := by
    have h5 := mul_lt_mul_of_pos_left h1 hB1
    have e : 4 * (|B| + 1) * (1 / (4 * (|B| + 1)) * (b / a) ^ n) = (b / a) ^ n := by
      field_simp
    rw [e] at h5
    exact h5.le
  have h3 : B * ((n : ℝ) + 1) ^ 2 ≤ (b / a) ^ n := by
    calc B * ((n : ℝ) + 1) ^ 2 ≤ |B| * ((n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg _)
      _ ≤ |B| * (4 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg B)
      _ ≤ 4 * (|B| + 1) * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
      _ ≤ (b / a) ^ n := h4
  calc B * ((n : ℝ) + 1) ^ 2 * a ^ n ≤ (b / a) ^ n * a ^ n :=
        mul_le_mul_of_nonneg_right h3 hapos.le
    _ = b ^ n := hba

/-- The dyadic decomposition of TeX 1955-1958: a number `a ≤ T₀` is at most
`T₀/2^{J+1}`, or `T₀/2^{j+1} ≤ a ≤ T₀/2^j` for some `j ≤ J`. -/
theorem dyadic_cases {a T0 : ℝ} (h : a ≤ T0) (J : ℕ) :
    a ≤ T0 / 2 ^ (J + 1)
      ∨ ∃ j ∈ Finset.range (J + 1), T0 / 2 ^ j / 2 ≤ a ∧ a ≤ T0 / 2 ^ j := by
  induction J with
  | zero =>
    rcases le_or_gt a (T0 / 2 ^ (0 + 1)) with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨0, Finset.mem_range.mpr (Nat.succ_pos 0), ?_, ?_⟩
      · rw [pow_zero, div_one]
        rw [zero_add, pow_one] at h1
        exact h1.le
      · rw [pow_zero, div_one]
        exact h
  | succ J ih =>
    rcases ih with h1 | ⟨j, hj, h2⟩
    · rcases le_or_gt a (T0 / 2 ^ (J + 1 + 1)) with h3 | h3
      · exact Or.inl h3
      · refine Or.inr ⟨J + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_, h1⟩
        have e : T0 / 2 ^ (J + 1) / 2 = T0 / 2 ^ (J + 1 + 1) := by
          rw [pow_succ 2 (J + 1), div_div]
        rw [e]
        exact h3.le
    · exact Or.inr ⟨j, Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), h2⟩

/-- The last dyadic level (the paper's `⌊-n log₂(1-p+ε)⌋`, TeX 1978): for
`1/2 ≤ a ≤ 1` there is `J ≤ m` with `2^J ≤ a^{-m} < 2^{J+1}`. -/
theorem exists_level {a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (m : ℕ) :
    ∃ J : ℕ, J ≤ m ∧ (2 : ℝ) ^ J ≤ (a ^ m)⁻¹ ∧ ((2 : ℝ) ^ (J + 1))⁻¹ < a ^ m := by
  have ha0 : 0 < a := by linarith
  have hpos : 0 < a ^ m := pow_pos ha0 m
  have hX : 1 ≤ (a ^ m)⁻¹ := (one_le_inv₀ hpos).mpr (pow_le_one₀ ha0.le ha1)
  obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near hX (by norm_num : (1 : ℝ) < 2)
  refine ⟨J, ?_, hJ1, ?_⟩
  · have hinv : a⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ ha0 two_pos]
      linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    have h2 : (a ^ m)⁻¹ ≤ (2 : ℝ) ^ m := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr ha0.le) hinv m
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hJ1.trans h2)
  · rw [inv_lt_comm₀ (by positivity) hpos]
    exact hJ2

/-- `c y ≤ x` gives `c x⁻¹ ≤ y⁻¹` for positive `x`, `y`. -/
theorem mul_inv_le_inv {c x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : c * y ≤ x) :
    c * x⁻¹ ≤ y⁻¹ := by
  rw [← div_eq_mul_inv, div_le_iff₀ hx, ← div_eq_inv_mul, le_div_iff₀ hy]
  exact h

/-- The size of `N ≤ ν/T` at a level `j ≤ J`, `T = (K/√m)/2^j`: at most
`(ν/K) B X` when `2^J ≤ X` and `√m ≤ B`. -/
theorem card_bound_le {N ν K sm X Y B : ℝ} {j J : ℕ} (hν : 0 < ν) (hK : 0 < K)
    (hsm : 0 < sm) (hjJ : j ≤ J) (hN : N ≤ ν / (K / sm / 2 ^ j)) (hJ : (2 : ℝ) ^ J ≤ X)
    (hsmB : sm ≤ B) (h6 : ν / K * B * X ≤ Y) : N ≤ Y := by
  have e : ν / (K / sm / 2 ^ j) = ν / K * sm * 2 ^ j := by
    field_simp
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hjJ
  have hνK : 0 < ν / K := div_pos hν hK
  have h2j : (0 : ℝ) ≤ 2 ^ j := by positivity
  calc N ≤ ν / K * sm * 2 ^ j := by
        rw [← e]
        exact hN
    _ ≤ ν / K * B * X :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsmB hνK.le) (h2.trans hJ) h2j
          (mul_nonneg hνK.le (hsm.le.trans hsmB))
    _ ≤ Y := h6

/-- **The computation of TeX 2082-2094.** With `T = T₀/2^j`, `j ≤ n + 1`,
`N ≤ ν/T` and `e^M ≥ 4 C₅₄ K ν G L`:
`C₅₄^{n+1} e^{-M(n+1)} (K N)^{n+1} (G L T)^n ≤ 2^{-(n+1)}/(G L T₀)`. -/
theorem level_term_le {C4 K ν G L T T0 M N : ℝ} {n j : ℕ} (hC4 : 0 < C4) (hK : 0 < K)
    (hν : 0 < ν) (hG : 0 < G) (hL : 0 < L) (hT0 : 0 < T0) (hT : T = T0 / 2 ^ j)
    (hj : j ≤ n + 1) (hN0 : 0 ≤ N) (hN : N ≤ ν / T)
    (hM : 4 * (C4 * K * ν * G * L) ≤ Real.exp M) :
    C4 ^ (n + 1) * (Real.exp (-(M * ((n + 1 : ℕ) : ℝ))) * (K * N) ^ (n + 1))
        * (G * L * T) ^ n
      ≤ (1 / 2) ^ (n + 1) / (G * L * T0) := by
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  have hTpos : 0 < T := by
    rw [hT]
    exact div_pos hT0 h2j
  have hΛ : 0 < C4 * K * ν * G * L := by positivity
  have hGLT : 0 < G * L * T := by positivity
  have hGLT0 : 0 < G * L * T0 := by positivity
  have h1 : (K * N) ^ (n + 1) ≤ (K * (ν / T)) ^ (n + 1) :=
    pow_le_pow_left₀ (mul_nonneg hK.le hN0) (mul_le_mul_of_nonneg_left hN hK.le) _
  have h2 : C4 ^ (n + 1) * (K * (ν / T)) ^ (n + 1) * (G * L * T) ^ n
      = (C4 * K * ν * G * L) ^ (n + 1) / (G * L * T) := by
    rw [eq_div_iff hGLT.ne', mul_assoc (C4 ^ (n + 1) * (K * (ν / T)) ^ (n + 1)),
      ← pow_succ, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
  have hexp : Real.exp (-(M * ((n + 1 : ℕ) : ℝ))) = (Real.exp M)⁻¹ ^ (n + 1) := by
    rw [← Real.exp_neg, ← Real.exp_natCast_mul]
    congr 1
    ring
  have h3 : (Real.exp M)⁻¹ ^ (n + 1) * (C4 * K * ν * G * L) ^ (n + 1)
      ≤ (1 / 4) ^ (n + 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (Real.exp_pos M).le) hΛ.le) ?_ _
    rw [inv_mul_le_iff₀ (Real.exp_pos M)]
    linarith
  have h4 : 1 / (G * L * T) ≤ 2 ^ (n + 1) / (G * L * T0) := by
    have e : 1 / (G * L * T) = 2 ^ j / (G * L * T0) := by
      rw [hT]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hGLT0.le
  have e4 : (1 / 4 : ℝ) * 2 = 1 / 2 := by norm_num
  calc C4 ^ (n + 1) * (Real.exp (-(M * ((n + 1 : ℕ) : ℝ))) * (K * N) ^ (n + 1))
        * (G * L * T) ^ n
      ≤ C4 ^ (n + 1) * (Real.exp (-(M * ((n + 1 : ℕ) : ℝ))) * (K * (ν / T)) ^ (n + 1))
        * (G * L * T) ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (pow_pos hC4 _).le)
          (pow_pos hGLT n).le
    _ = (Real.exp M)⁻¹ ^ (n + 1) * (C4 * K * ν * G * L) ^ (n + 1) * (1 / (G * L * T)) := by
        rw [hexp, mul_one_div, mul_div_assoc, ← h2]
        ring
    _ ≤ (1 / 4) ^ (n + 1) * (2 ^ (n + 1) / (G * L * T0)) :=
        mul_le_mul h3 h4 (by positivity) (by positivity)
    _ = (1 / 2) ^ (n + 1) / (G * L * T0) := by
        rw [← mul_div_assoc, ← mul_pow, e4]

/-- **The final sum** (TeX 2098-2106). `am = (1-p+ε)^m`, `hm = 2^{-m}`,
`sm = √m`, `P = 2^{J+1}`, `Jr = J`, `w = m + 1`, `bm` the target. -/
theorem assemble {am hm δ L K G t ν sm w Jr P bm : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hK : 0 < K)
    (hG : 0 < G) (hν : 0 < ν) (hhm0 : 0 ≤ hm) (hhm : hm ≤ am) (hsm1 : 1 ≤ sm)
    (hsmw : sm ≤ w) (hJ : Jr + 1 ≤ w) (hP : 0 < P) (hu : P⁻¹ ≤ am)
    (hfin : (1 + δ⁻¹ * (2 + L * K + 1 / (G * L * K))) * w ^ 2 * am ≤ bm) :
    am + δ⁻¹ * (am + L * (K / sm / P) + L * (t / ν)
        + (Jr + 1) * (hm + hm / (G * L * (K / sm))))
      ≤ bm + L / (δ * ν) * t := by
  have ham : 0 ≤ am := hhm0.trans hhm
  have hsm0 : 0 < sm := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hw2 : 1 ≤ w ^ 2 := by nlinarith
  have hww : w ≤ w ^ 2 := by nlinarith
  have hδi : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hGLK : 0 < G * L * K := by positivity
  have hc : 0 ≤ 1 / (G * L * K) := by positivity
  have hwam : 0 ≤ w ^ 2 * am := mul_nonneg (by positivity) ham
  -- the threshold-scale term
  have X1 : L * (K / sm / P) ≤ L * K * am := by
    have h1 : K / sm ≤ K := div_le_self hK.le hsm1
    have h2 : K / sm / P = K / sm * P⁻¹ := div_eq_mul_inv _ _
    rw [h2, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h1 hu (inv_nonneg.mpr hP.le) hK.le) hL.le
  -- one level
  have X2 : hm / (G * L * (K / sm)) ≤ w * am * (1 / (G * L * K)) := by
    have e : hm / (G * L * (K / sm)) = hm * sm * (1 / (G * L * K)) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hc
    calc hm * sm ≤ am * w := mul_le_mul hhm hsmw hsm0.le ham
      _ = w * am := mul_comm _ _
  -- all levels
  have X3 : (Jr + 1) * (hm + hm / (G * L * (K / sm)))
      ≤ w ^ 2 * am * (1 + 1 / (G * L * K)) := by
    have h1 : hm + hm / (G * L * (K / sm)) ≤ am + w * am * (1 / (G * L * K)) :=
      add_le_add hhm X2
    have h0 : 0 ≤ am + w * am * (1 / (G * L * K)) :=
      add_nonneg ham (mul_nonneg (mul_nonneg (by linarith) ham) hc)
    have h2 : (Jr + 1) * (hm + hm / (G * L * (K / sm)))
        ≤ w * (am + w * am * (1 / (G * L * K))) :=
      mul_le_mul hJ h1 (add_nonneg hhm0 (div_nonneg hhm0 (by positivity))) (by linarith)
    have h3 : w * am ≤ w ^ 2 * am := mul_le_mul_of_nonneg_right hww ham
    have h4 : w * (am + w * am * (1 / (G * L * K)))
        = w * am + w ^ 2 * am * (1 / (G * L * K)) := by ring
    have h5 : w ^ 2 * am * (1 + 1 / (G * L * K))
        = w ^ 2 * am + w ^ 2 * am * (1 / (G * L * K)) := by ring
    linarith
  have X4 : am ≤ w ^ 2 * am := by
    have h := mul_le_mul_of_nonneg_right hw2 ham
    linarith
  have X5 : L * K * am ≤ L * K * (w ^ 2 * am) :=
    mul_le_mul_of_nonneg_left X4 (by positivity)
  have e1 : δ⁻¹ * (L * (t / ν)) = L / (δ * ν) * t := by
    field_simp
  have hstep : am + δ⁻¹ * (am + L * (K / sm / P) + L * (t / ν)
        + (Jr + 1) * (hm + hm / (G * L * (K / sm))))
      ≤ w ^ 2 * am + δ⁻¹ * (w ^ 2 * am + L * K * (w ^ 2 * am) + L * (t / ν)
        + w ^ 2 * am * (1 + 1 / (G * L * K))) :=
    add_le_add X4 (mul_le_mul_of_nonneg_left (by linarith) hδi)
  have e2 : w ^ 2 * am + δ⁻¹ * (w ^ 2 * am + L * K * (w ^ 2 * am) + L * (t / ν)
        + w ^ 2 * am * (1 + 1 / (G * L * K)))
      = (1 + δ⁻¹ * (2 + L * K + 1 / (G * L * K))) * w ^ 2 * am + δ⁻¹ * (L * (t / ν)) := by
    ring
  rw [e2, e1] at hstep
  linarith

/-- The restriction `√n ≥ 2K/ν` of TeX 1921, as `K/√m ≤ ν/2`. -/
theorem div_sqrt_le_half {K ν : ℝ} (hK : 0 < K) (hν : 0 < ν) {m : ℕ}
    (hm : ⌈(2 * K / ν) ^ 2⌉₊ ≤ m) : K / Real.sqrt m ≤ ν / 2 := by
  have h1 : (2 * K / ν) ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have h0 : 0 < 2 * K / ν := by positivity
  have h2 : 2 * K / ν ≤ Real.sqrt m := (Real.le_sqrt' h0).mpr h1
  have hs : 0 < Real.sqrt m := lt_of_lt_of_le h0 h2
  rw [div_le_iff₀ hs]
  rw [div_le_iff₀ hν] at h2
  linarith

/-- The restriction `δ ≥ 1/n` of TeX 1862. -/
theorem one_div_cast_le {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm0 : 0 < m) (hm : ⌈1 / δ⌉₊ ≤ m) :
    1 / (m : ℝ) ≤ δ := by
  have h1 : 1 / δ ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  exact (one_div_le hδ (Nat.cast_pos.mpr hm0)).mp h1

/-- `√m ≤ m + 1`. -/
theorem sqrt_le_add_one {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith⟩

/-- A number `M ≥ 1` with `e^M ≥ x`. -/
theorem exists_exp_ge (x : ℝ) : ∃ M : ℝ, 1 ≤ M ∧ x ≤ Real.exp M := by
  refine ⟨max 1 x, le_max_left _ _, ?_⟩
  have h := Real.add_one_le_exp (max 1 x)
  have h2 : x ≤ max 1 x := le_max_right _ _
  linarith

end

end Tikhomirov.TheoremA
