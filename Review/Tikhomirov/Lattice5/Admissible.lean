module

public import Review.Tikhomirov.Statements
public import Review.Tikhomirov.Lattice
public import Review.Tikhomirov.Lattice5.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Lemma 5.6: `𝒜(n, δ, ν, T)` is admissible

`admissibilityOfA_holds : Statements.admissibilityOfA`: Lemma 5.6 of
Tikhomirov's paper (TeX 1898-1906). The paper gives no proof (a four-line
sketch is commented out, TeX 1907-1915). With `D = 1/(√δ ν)` the constants are

* `n₀ = ⌈121 D²⌉₊ = ⌈121/(δ ν²)⌉₊`,
* `K = 132 D = 132/(√δ ν)`.

Notation: `N = ⌊ν/T⌋ - 1 ≥ 1` (since `ν/T ≥ 2`), so `N + 1 ≤ ν/T < N + 2 ≤ 3N`;
the removed interval `[1 - ⌊ν/T⌋, ⌊ν/T⌋ - 1]` is `[-N, N]`. Every factor is
`A_i = [-⌈ρ_i/T⌉ - 1, ⌈ρ_i/T⌉ + 1]`, with `[-N, N]` removed when `i ≤ δ n`,
where `ρ_1 = 2√n`, `ρ_i = √8/√δ` for `i > δ n` and `ρ_i = 2^{(j+3)/2}/√δ` in
the block `j` (`boxA_cases`). Then `ρ(N+1) ≤ ρ/T ≤ 3ρN/ν` and:

1. symmetry: clear;
2. `i > δ n`: an interval of cardinality `2⌈ρ/T⌉ + 3 ≥ 2N + 1` (`ρ ≥ 1`); the
   first index does not occur here because `δ n ≥ 1` for `n ≥ n₀`;
3. `i ≤ δ n`: `ρ ≥ 2`, so `⌈ρ/T⌉ ≥ 2N` and the set is
   `[-⌈ρ/T⌉ - 1, -N - 1] ∪ [N + 1, ⌈ρ/T⌉ + 1]`, of cardinality
   `2(⌈ρ/T⌉ + 1 - N) ≥ 2N`;
4. `|A_i| ≤ 2ρ_i/T + 5 ≤ 11 ρ_i N/ν` and `ρ_i ≤ (4/√δ) · n/i` for every `i`
   (for the block `j`: `2^{(j+3)/2} ≤ 4 · 2^{j-1} ≤ 4 δ n / i`), so
   `∏ |A_i| ≤ (44 D N)^n n^n/n! ≤ (44 e D N)^n ≤ (132 D N)^n`. This uses the
   crude `2^{j/2} ≤ 2^j`; the product `∏ n/i = n^n/n! ≤ e^n` absorbs it;
5. `max A_i ≤ ⌈ρ_i/T⌉ + 1 < 3ρ_i N/ν + 2`, `ρ_i ≤ 3√n/√δ`, and
   `9 D √n N + 2 ≤ n N` because `√n ≥ 11 D`.
-/

namespace Tikhomirov.Lattice5

open Finset

noncomputable section

/-! ## The integer boxes -/

theorem boxRange_neg_mem {r : ℝ} {a : ℤ} (h : a ∈ boxRange r) : -a ∈ boxRange r := by
  unfold boxRange at h ⊢
  rw [mem_Icc] at h ⊢
  omega

theorem boxHole_neg_mem {ν T : ℝ} {a : ℤ} (h : -a ∈ boxHole ν T) : a ∈ boxHole ν T := by
  unfold boxHole at h ⊢
  rw [mem_Icc] at h ⊢
  omega

theorem lt_of_mem_boxRange {r : ℝ} {a : ℤ} (h : a ∈ boxRange r) : (a : ℝ) < r + 2 := by
  unfold boxRange at h
  rw [mem_Icc] at h
  have h1 : (a : ℝ) ≤ ((⌈r⌉ + 1 : ℤ) : ℝ) := Int.cast_le.mpr h.2
  push_cast at h1
  have h2 := Int.ceil_lt_add_one r
  linarith

theorem card_boxRange {r : ℝ} (hr : 0 ≤ r) : ((boxRange r).card : ℤ) = 2 * ⌈r⌉ + 3 := by
  unfold boxRange
  have hc : 0 ≤ ⌈r⌉ := Int.ceil_nonneg hr
  rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  ring

theorem card_boxRange_le {r : ℝ} (hr : 0 ≤ r) : ((boxRange r).card : ℝ) ≤ 2 * r + 5 := by
  have h1 : (((boxRange r).card : ℤ) : ℝ) = ((2 * ⌈r⌉ + 3 : ℤ) : ℝ) :=
    congrArg (fun z : ℤ => (z : ℝ)) (card_boxRange hr)
  push_cast at h1
  have h2 := Int.ceil_lt_add_one r
  linarith

/-- Second condition of admissibility for one factor. -/
theorem interval_facts {r : ℝ} {N : ℕ} (hr : (N : ℝ) ≤ r) :
    IsInterval (boxRange r) ∧ 2 * N + 1 ≤ (boxRange r).card := by
  refine ⟨⟨_, _, rfl⟩, ?_⟩
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc : (N : ℤ) ≤ ⌈r⌉ := by
    have h : (((N : ℤ) : ℤ) : ℝ) ≤ ((⌈r⌉ : ℤ) : ℝ) := by
      push_cast
      exact hr.trans (Int.le_ceil r)
    exact Int.cast_le.mp h
  have h2 := card_boxRange (r := r) (by linarith)
  omega

/-- Third condition of admissibility for one factor: the removed interval is
`[-N, N]`, and `⌈r⌉ ≥ 2N`. -/
theorem sdiff_facts {r ν T : ℝ} {N : ℕ} (hF : ⌊ν / T⌋ = (N : ℤ) + 1)
    (hr : 2 * (N : ℝ) ≤ r) :
    IsTwoIntervals (boxRange r \ boxHole ν T) ∧
      2 * N ≤ (boxRange r \ boxHole ν T).card ∧
      ∀ a ∈ boxRange r \ boxHole ν T, a ∉ Finset.Icc (-(N : ℤ)) N := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc : 2 * (N : ℤ) ≤ ⌈r⌉ := by
    have h : ((2 * (N : ℤ) : ℤ) : ℝ) ≤ ((⌈r⌉ : ℤ) : ℝ) := by
      push_cast
      exact hr.trans (Int.le_ceil r)
    exact Int.cast_le.mp h
  have e1 : 1 - ((N : ℤ) + 1) = -(N : ℤ) := by ring
  have e2 : (N : ℤ) + 1 - 1 = (N : ℤ) := by ring
  have hhole : boxHole ν T = Finset.Icc (-(N : ℤ)) N := by
    unfold boxHole
    rw [hF, e1, e2]
  rw [hhole]
  refine ⟨⟨-⌈r⌉ - 1, -(N : ℤ) - 1, (N : ℤ) + 1, ⌈r⌉ + 1, ?_⟩, ?_, ?_⟩
  · unfold boxRange
    ext a
    simp only [mem_sdiff, mem_Icc, mem_union]
    omega
  · have h1 := le_card_sdiff (Finset.Icc (-(N : ℤ)) N) (boxRange r)
    have h2 := card_boxRange (r := r) (by linarith)
    have h3 : ((Finset.Icc (-(N : ℤ)) N).card : ℤ) = 2 * N + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      ring
    omega
  · intro a ha
    exact (mem_sdiff.mp ha).2

/-! ## Comparison of `1/T` with `N = ⌊ν/T⌋ - 1` -/

theorem floor_facts {ν T : ℝ} (hT : 0 < T) (hT2 : T ≤ ν / 2) :
    ∃ N : ℕ, ⌊ν / T⌋₊ - 1 = N ∧ 1 ≤ N ∧ ⌊ν / T⌋ = (N : ℤ) + 1 ∧
      (N : ℝ) + 1 ≤ ν / T ∧ ν / T < (N : ℝ) + 2 := by
  have hq : 2 ≤ ν / T := by
    rw [le_div_iff₀ hT]
    linarith
  have hq0 : 0 ≤ ν / T := by linarith
  have hF2 : 2 ≤ ⌊ν / T⌋₊ := Nat.le_floor (by exact_mod_cast hq)
  have hFle : (⌊ν / T⌋₊ : ℝ) ≤ ν / T := Nat.floor_le hq0
  have hFlt : ν / T < (⌊ν / T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hFint : ((⌊ν / T⌋₊ : ℕ) : ℤ) = ⌊ν / T⌋ := Int.natCast_floor_eq_floor hq0
  have hcast : ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ) = (⌊ν / T⌋₊ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨⌊ν / T⌋₊ - 1, rfl, by omega, ?_, ?_, ?_⟩
  · rw [← hFint]
    omega
  · rw [hcast]
    linarith
  · rw [hcast]
    linarith

theorem ratio_ge {ρ ν T : ℝ} {N : ℕ} (hρ : 0 ≤ ρ) (hT : 0 < T) (hν1 : ν ≤ 1)
    (hNle : (N : ℝ) + 1 ≤ ν / T) : ρ * ((N : ℝ) + 1) ≤ ρ / T := by
  have h1 : ν / T ≤ 1 / T := (div_le_div_iff_of_pos_right hT).mpr hν1
  have h2 : ρ / T = ρ * (1 / T) := by ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left (hNle.trans h1) hρ

theorem ratio_le {ρ ν T : ℝ} {N : ℕ} (hρ : 0 ≤ ρ) (hν : 0 < ν) (hN1 : 1 ≤ N)
    (hNlt : ν / T < (N : ℝ) + 2) : ρ / T ≤ 3 * ρ * N / ν := by
  rw [le_div_iff₀ hν]
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h2 : ρ / T * ν = ρ * (ν / T) := by ring
  rw [h2]
  calc ρ * (ν / T) ≤ ρ * ((N : ℝ) + 2) := mul_le_mul_of_nonneg_left hNlt.le hρ
    _ ≤ ρ * (3 * N) := mul_le_mul_of_nonneg_left (by linarith) hρ
    _ = 3 * ρ * N := by ring

/-! ## The factors of `𝒜(n, δ, ν, T)` -/

/-- Each factor of `𝒜(n, δ, ν, T)` is `[-⌈ρ/T⌉ - 1, ⌈ρ/T⌉ + 1]`, with the
interval `[1 - ⌊ν/T⌋, ⌊ν/T⌋ - 1]` removed when `i ≤ δ n`; the radius `ρ ≥ 1`
(`≥ 2` when `i ≤ δ n`) is at most `(4/√δ) n/i` and at most `3√n/√δ`. The index
`i` of the paper is `(i : ℕ) + 1`. Needs `δ n ≥ 1`. -/
theorem boxA_cases {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hδn : 1 ≤ δ * n)
    (ν T : ℝ) (i : Fin n) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ρ ≤ 4 / Real.sqrt δ * (n / ((i : ℝ) + 1)) ∧
      ρ ≤ 3 * Real.sqrt n / Real.sqrt δ ∧
      ((δ * n < (i : ℝ) + 1 ∧ boxA n δ ν T i = boxRange (ρ / T)) ∨
        ((i : ℝ) + 1 ≤ δ * n ∧ 2 ≤ ρ ∧
          boxA n δ ν T i = boxRange (ρ / T) \ boxHole ν T)) := by
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsδ1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hδn' : δ * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right hδ1 hn0
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hsn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  have hsn0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hmul : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0
  have hsn_le : Real.sqrt n ≤ n := by
    have h := le_mul_of_one_le_left hsn0 hsn1
    rw [hmul] at h
    exact h
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hkpos : (0 : ℝ) < (i : ℝ) + 1 := by linarith
  have hkn : (i : ℝ) + 1 ≤ n := by
    have h : ((i : ℕ) + 1 : ℕ) ≤ n := i.isLt
    exact_mod_cast h
  have hratio : 1 ≤ (n : ℝ) / ((i : ℝ) + 1) := by
    rw [le_div_iff₀ hkpos]
    linarith
  have h4 : 4 ≤ 4 / Real.sqrt δ := by
    rw [le_div_iff₀ hsδ]
    linarith
  have h4pos : (0 : ℝ) ≤ 4 / Real.sqrt δ := by linarith
  by_cases h0 : (i : ℕ) = 0
  · -- the first coordinate
    have hi0' : (i : ℝ) = 0 := by exact_mod_cast h0
    refine ⟨2 * Real.sqrt n, by linarith, ?_, ?_, Or.inr ⟨by rw [hi0']; linarith, by linarith, ?_⟩⟩
    · rw [hi0', zero_add, div_one]
      calc 2 * Real.sqrt n ≤ 4 * n := by linarith
        _ ≤ 4 / Real.sqrt δ * n := mul_le_mul_of_nonneg_right h4 hn0
    · rw [le_div_iff₀ hsδ]
      have h := mul_le_mul_of_nonneg_left hsδ1 (mul_nonneg zero_le_two hsn0)
      linarith
    · unfold boxA
      rw [ite_eq_left h0]
  · by_cases h1 : δ * n < (i : ℝ) + 1
    · -- `i > δ n`
      have h8a : (2 : ℝ) ≤ Real.sqrt 8 := by
        have h := Real.sqrt_le_sqrt (show (2 : ℝ) ^ 2 ≤ 8 by norm_num)
        rw [Real.sqrt_sq (by norm_num)] at h
        exact h
      have h8b : Real.sqrt 8 ≤ 3 := by
        have h := Real.sqrt_le_sqrt (show (8 : ℝ) ≤ 3 ^ 2 by norm_num)
        rw [Real.sqrt_sq (by norm_num)] at h
        exact h
      refine ⟨Real.sqrt 8 / Real.sqrt δ, ?_, ?_, ?_, Or.inl ⟨h1, ?_⟩⟩
      · rw [le_div_iff₀ hsδ]
        linarith
      · calc Real.sqrt 8 / Real.sqrt δ ≤ 4 / Real.sqrt δ :=
              (div_le_div_iff_of_pos_right hsδ).mpr (by linarith)
          _ = 4 / Real.sqrt δ * 1 := (mul_one _).symm
          _ ≤ 4 / Real.sqrt δ * (n / ((i : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hratio h4pos
      · exact (div_le_div_iff_of_pos_right hsδ).mpr (by linarith)
      · unfold boxA
        rw [ite_eq_right h0, ite_eq_left h1, div_div]
    · -- the blocks
      have h1' : (i : ℝ) + 1 ≤ δ * n := not_lt.mp h1
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have hspec := blockIndex_spec (δ := δ) (n := n) (i := (i : ℕ) + 1) (Nat.succ_pos _)
        (by push_cast; exact h1')
      obtain ⟨J, hJ⟩ : ∃ J : ℕ, blockIndex δ n ((i : ℕ) + 1) = J + 1 := ⟨_, rfl⟩
      rw [hJ, Nat.add_sub_cancel] at hspec
      push_cast at hspec
      obtain ⟨-, hs2⟩ := hspec
      have hP : (0 : ℝ) < 2 ^ J := by positivity
      have hP1 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
      obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ ((((J + 1 : ℕ) : ℝ) + 3) / 2) := ⟨_, rfl⟩
      have hRpos : 0 < R := by
        rw [hR]
        exact Real.rpow_pos_of_pos (by norm_num) _
      have hRsq : R * R = 16 * 2 ^ J := by
        have h := rpow_half_sq (J + 1 + 3)
        rw [Nat.cast_add (J + 1) 3, Nat.cast_ofNat, ← hR] at h
        rw [← sq, h]
        ring
      have hR4 : 4 ≤ R := by
        by_contra hc
        have h := mul_self_lt_mul_self hRpos.le (not_le.mp hc)
        linarith
      have hR4P : R ≤ 4 * 2 ^ J := by
        by_contra hc
        have h := mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 4 * 2 ^ J) (not_le.mp hc)
        have h' := mul_le_mul_of_nonneg_left hP1 hP.le
        linarith
      have h2P : 2 * (2 : ℝ) ^ J ≤ δ * n := by
        have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ (i : ℝ) + 1 by linarith) hP.le
        linarith
      have hR3 : R ≤ 3 * Real.sqrt n := by
        by_contra hc
        have h := mul_self_lt_mul_self (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt n)
          (not_le.mp hc)
        have h' : 3 * Real.sqrt n * (3 * Real.sqrt n) = 9 * (Real.sqrt n * Real.sqrt n) := by
          ring
        rw [h', hmul] at h
        linarith
      have hPk : (2 : ℝ) ^ J ≤ n / ((i : ℝ) + 1) := by
        rw [le_div_iff₀ hkpos]
        linarith
      refine ⟨R / Real.sqrt δ, ?_, ?_, ?_, Or.inr ⟨h1', ?_, ?_⟩⟩
      · rw [le_div_iff₀ hsδ]
        linarith
      · calc R / Real.sqrt δ ≤ 4 * (n / ((i : ℝ) + 1)) / Real.sqrt δ :=
              (div_le_div_iff_of_pos_right hsδ).mpr (by linarith)
          _ = 4 / Real.sqrt δ * (n / ((i : ℝ) + 1)) := by ring
      · exact (div_le_div_iff_of_pos_right hsδ).mpr hR3
      · rw [le_div_iff₀ hsδ]
        linarith
      · unfold boxA
        rw [ite_eq_right h0, ite_eq_right h1, hJ, hR, div_div]

/-! ## Lemma 5.6 -/

theorem prod_fin_add_one (n : ℕ) : ∏ i : Fin n, ((i : ℝ) + 1) = (n.factorial : ℝ) := by
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => (k : ℝ) + 1) n,
    ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
  exact prod_congr rfl fun k _ => (Nat.cast_succ k).symm

/-- `n^n / n! ≤ 3^n`. -/
theorem pow_div_factorial_le_three_pow (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ 3 ^ n := by
  have h1 := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have h2 : Real.exp (n : ℝ) = Real.exp 1 ^ n := (Real.exp_one_pow n).symm
  have h3 : Real.exp 1 ^ n ≤ 3 ^ n :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le n
  linarith

/-- **Lemma 5.6** (TeX 1898-1906): for `δ ∈ (0, 1/2]`, `ν ∈ (0, 1]`, with
`D = 1/(√δ ν)`, `n₀ = ⌈121 D²⌉₊` and `K = 132 D`: for `n ≥ n₀`, `T ∈ (0, ν/2]`
and `N = ⌊ν/T⌋ - 1` the set `𝒜(n, δ, ν, T)` is `(N, n, K, δ)`-admissible. -/
theorem admissibilityOfA_holds : Statements.admissibilityOfA := by
  intro δ ν hδ hδ1 hν hν1
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsδ1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 / (Real.sqrt δ * ν) := ⟨_, rfl⟩
  have hsν : 0 < Real.sqrt δ * ν := mul_pos hsδ hν
  have hDpos : 0 < D := by
    rw [hD]
    exact div_pos one_pos hsν
  have hDeq : D * (Real.sqrt δ * ν) = 1 := by
    rw [hD]
    exact one_div_mul_cancel hsν.ne'
  have hDδ : 1 ≤ D * Real.sqrt δ := by
    have h := mul_le_mul_of_nonneg_left hν1 (mul_pos hDpos hsδ).le
    linarith
  have hD1 : 1 ≤ D := by
    have h := mul_le_mul_of_nonneg_left hsδ1 hDpos.le
    linarith
  have hδD : 1 ≤ δ * D ^ 2 := by
    have h := mul_le_mul hDδ hDδ zero_le_one (mul_pos hDpos hsδ).le
    have h' : D * Real.sqrt δ * (D * Real.sqrt δ)
        = (Real.sqrt δ * Real.sqrt δ) * D ^ 2 := by ring
    rw [h', Real.mul_self_sqrt hδ.le] at h
    linarith
  refine ⟨⌈121 * D ^ 2⌉₊, 132 * D,
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos (by norm_num) (pow_pos hDpos 2))),
    by linarith, ?_⟩
  intro n hn T hT hT2
  obtain ⟨N, hN, hN1, hF, hNle, hNlt⟩ := floor_facts hT hT2
  rw [hN]
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn121 : 121 * D ^ 2 ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hδn : 1 ≤ δ * n := by
    have h := mul_le_mul_of_nonneg_left hn121 hδ.le
    linarith
  have hsn0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hmul : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0
  have hsn11 : 11 * D ≤ Real.sqrt n := by
    by_contra hc
    have h := mul_self_lt_mul_self hsn0 (not_le.mp hc)
    rw [hmul] at h
    have h' : 11 * D * (11 * D) = 121 * D ^ 2 := by ring
    linarith
  have hsn1 : 1 ≤ Real.sqrt n := by linarith
  have hcases := fun i : Fin n => boxA_cases hδ hδ1 hδn ν T i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- symmetry
    intro i a ha
    obtain ⟨ρ, -, -, -, h | h⟩ := hcases i
    · rw [h.2] at ha ⊢
      exact boxRange_neg_mem ha
    · rw [h.2.2] at ha ⊢
      rw [mem_sdiff] at ha ⊢
      exact ⟨boxRange_neg_mem ha.1, fun hh => ha.2 (boxHole_neg_mem hh)⟩
  · -- `i > δ n`: intervals
    intro i hi
    obtain ⟨ρ, hρ1, -, -, h | h⟩ := hcases i
    · rw [h.2]
      refine interval_facts ?_
      have h1 := ratio_ge (ρ := ρ) (by linarith) hT hν1 hNle
      have h2 := mul_le_mul_of_nonneg_right hρ1 (by linarith : (0 : ℝ) ≤ (N : ℝ) + 1)
      linarith
    · exact absurd hi (not_lt.mpr h.1)
  · -- `i ≤ δ n`: two intervals
    intro i hi
    obtain ⟨ρ, hρ1, -, -, h | h⟩ := hcases i
    · exact absurd h.1 (not_lt.mpr hi)
    · rw [h.2.2]
      refine sdiff_facts hF ?_
      have h1 := ratio_ge (ρ := ρ) (by linarith) hT hν1 hNle
      have h2 := mul_le_mul_of_nonneg_right h.2.1 (by linarith : (0 : ℝ) ≤ (N : ℝ) + 1)
      linarith
  · -- the product of the cardinalities
    have hbound : ∀ i : Fin n,
        ((boxA n δ ν T i).card : ℝ) ≤ 44 * D * N * (n / ((i : ℝ) + 1)) := by
      intro i
      obtain ⟨ρ, hρ1, hρ2, -, h⟩ := hcases i
      have hρ0 : (0 : ℝ) ≤ ρ := by linarith
      have hc : ((boxA n δ ν T i).card : ℝ) ≤ 2 * (ρ / T) + 5 := by
        rcases h with h | h
        · rw [h.2]
          exact card_boxRange_le (div_nonneg hρ0 hT.le)
        · rw [h.2.2]
          exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans
            (card_boxRange_le (div_nonneg hρ0 hT.le))
      have hr := ratio_le hρ0 hν hN1 hNlt
      have hq : 1 ≤ ρ * N / ν := by
        rw [le_div_iff₀ hν]
        have h' := mul_le_mul hρ1 hN1' zero_le_one hρ0
        linarith
      have h3 : 3 * ρ * N / ν = 3 * (ρ * N / ν) := by ring
      have h4 : ρ * N / ν ≤ 4 * D * N * (n / ((i : ℝ) + 1)) := by
        have h5 : ρ * N / ν ≤ 4 / Real.sqrt δ * (n / ((i : ℝ) + 1)) * N / ν :=
          (div_le_div_iff_of_pos_right hν).mpr
            (mul_le_mul_of_nonneg_right hρ2 (by linarith))
        have h6 : 4 / Real.sqrt δ * (n / ((i : ℝ) + 1)) * N / ν
            = 4 * D * N * (n / ((i : ℝ) + 1)) := by
          rw [hD]
          ring
        linarith
      linarith
    calc ∏ i, ((boxA n δ ν T i).card : ℝ)
        ≤ ∏ i : Fin n, (44 * D * N * (n / ((i : ℝ) + 1))) :=
          prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hbound i)
      _ = (44 * D * N) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
          rw [prod_mul_distrib, prod_const, prod_div_distrib, prod_const, card_univ,
            Fintype.card_fin, prod_fin_add_one]
      _ ≤ (44 * D * N) ^ n * 3 ^ n :=
          mul_le_mul_of_nonneg_left (pow_div_factorial_le_three_pow n)
            (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hDpos.le) (Nat.cast_nonneg N)) n)
      _ = (132 * D * N) ^ n := by
          rw [← mul_pow]
          ring
  · -- `max A_i < n N`
    intro i a ha
    obtain ⟨ρ, hρ1, -, hρ3, h⟩ := hcases i
    have hρ0 : (0 : ℝ) ≤ ρ := by linarith
    have ha' : a ∈ boxRange (ρ / T) := by
      rcases h with h | h
      · rw [h.2] at ha
        exact ha
      · rw [h.2.2] at ha
        exact (mem_sdiff.mp ha).1
    have h1 := lt_of_mem_boxRange ha'
    have hr := ratio_le hρ0 hν hN1 hNlt
    have h2 : 3 * ρ * N / ν ≤ 9 * D * Real.sqrt n * N := by
      have h5 : 3 * ρ * N / ν ≤ 3 * (3 * Real.sqrt n / Real.sqrt δ) * N / ν :=
        (div_le_div_iff_of_pos_right hν).mpr
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hρ3 (by norm_num)) (by linarith))
      have h6 : 3 * (3 * Real.sqrt n / Real.sqrt δ) * N / ν = 9 * D * Real.sqrt n * N := by
        rw [hD]
        ring
      linarith
    have h3 : 9 * D * Real.sqrt n * N + 2 ≤ n * N := by
      have hA : 11 * D * Real.sqrt n ≤ n := by
        have h := mul_le_mul_of_nonneg_right hsn11 hsn0
        rw [hmul] at h
        exact h
      have hB : 1 * 1 ≤ D * Real.sqrt n := mul_le_mul hD1 hsn1 zero_le_one hDpos.le
      have hC : 11 * D * Real.sqrt n * N ≤ n * N :=
        mul_le_mul_of_nonneg_right hA (by linarith)
      have hE : 1 * 1 * 1 ≤ D * Real.sqrt n * N :=
        mul_le_mul hB hN1' zero_le_one (by linarith)
      linarith
    have h4 : (a : ℝ) < (((n : ℤ) * (N : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_lt.mp h4

end

end Tikhomirov.Lattice5
