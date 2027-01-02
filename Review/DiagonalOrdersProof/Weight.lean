module

public import Review.DiagonalExpansionProof.Eval
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-! # The factor n^k / (n)_k to every order in 1 / n -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalOrders
open Finset DiagonalExpansion
open scoped Nat

/-- H_i(k) = [x^i] ∏_{t < k} (1 - t x)^(-1). -/
def hs (i k : ℕ) : ℝ := PowerSeries.coeff i (∏ t ∈ range k, (1 - PowerSeries.C (t : ℝ) * PowerSeries.X)⁻¹)

theorem hs_zero (k : ℕ) : hs 0 k = 1 := by
  rw [hs, PowerSeries.coeff_zero_eq_constantCoeff, map_prod, prod_eq_one]
  intro t _
  rw [PowerSeries.constantCoeff_inv]; simp

theorem hs_none (i : ℕ) : hs (i + 1) 0 = 0 := by
  rw [hs, range_zero, prod_empty, PowerSeries.coeff_one, if_neg (by omega)]

theorem hs_succ (i k : ℕ) : hs (i + 1) (k + 1) = hs (i + 1) k + k * hs i (k + 1) := by
  have h : (∏ t ∈ range (k + 1), (1 - PowerSeries.C (t : ℝ) * PowerSeries.X)⁻¹) * (1 - PowerSeries.C (k : ℝ) * PowerSeries.X) =
      ∏ t ∈ range k, (1 - PowerSeries.C (t : ℝ) * PowerSeries.X)⁻¹ := by
    rw [prod_range_succ, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  have h1 := congrArg (PowerSeries.coeff (i + 1)) h
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C] at h1
  rw [hs, hs, hs, ← h1]; ring

theorem hs_nonneg (i : ℕ) : ∀ k, 0 ≤ hs i k := by
  induction i with
  | zero => intro k; rw [hs_zero]; norm_num
  | succ i ih =>
    intro k
    induction k with
    | zero => rw [hs_none]
    | succ k ihk => rw [hs_succ]; have := ih (k + 1); positivity

theorem hs_le (i : ℕ) : ∀ k, hs i k ≤ (k : ℝ) ^ (2 * i) := by
  induction i with
  | zero => intro k; rw [hs_zero]; simp
  | succ i ih =>
    intro k
    induction k with
    | zero => rw [hs_none]; positivity
    | succ k ihk =>
      rw [hs_succ]
      have h1 := mul_le_mul_of_nonneg_left (ih (k + 1)) (Nat.cast_nonneg (α := ℝ) k)
      push_cast at h1 ⊢
      have k0 : (0 : ℝ) ≤ k := by positivity
      have h2 : (k : ℝ) ^ (2 * (i + 1)) ≤ ((k : ℝ) + 1) ^ (2 * i) * k ^ 2 := by
        rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]; gcongr; linarith
      calc _ ≤ ((k : ℝ) + 1) ^ (2 * i) * k ^ 2 + k * (k + 1) ^ (2 * i) := by linarith
        _ = ((k : ℝ) + 1) ^ (2 * i) * (k ^ 2 + k) := by ring
        _ ≤ ((k : ℝ) + 1) ^ (2 * i) * (k + 1) ^ 2 := by gcongr; nlinarith
        _ = _ := by rw [← pow_add]; rfl

/-- The first r terms. -/
def Ws (r n k : ℕ) : ℝ := ∑ i ∈ range r, hs i k / (n : ℝ) ^ i

theorem Ws_succ (r n k : ℕ) (hn : 1 ≤ n) : Ws (r + 1) n (k + 1) = Ws (r + 1) n k + k / n * Ws r n (k + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Ws, Ws, Ws, sum_range_succ', sum_range_succ' _ r, hs_zero, hs_zero, mul_sum]
  rw [sum_congr rfl fun i _ => by rw [hs_succ, add_div], sum_add_distrib]
  have : ∀ i ∈ range r, (k : ℝ) * hs i (k + 1) / (n : ℝ) ^ (i + 1) = k / n * (hs i (k + 1) / (n : ℝ) ^ i) := by
    intro i _; rw [pow_succ]; field_simp
  rw [sum_congr rfl this]; ring

theorem Ws_none (r n : ℕ) : Ws (r + 1) n 0 = 1 := by
  rw [Ws, sum_range_succ', hs_zero, sum_eq_zero fun i _ => by rw [hs_none, zero_div]]; simp

/-- Taylor's formula for the factor. -/
theorem om_taylor (n : ℕ) (hn : 1 ≤ n) (r : ℕ) : ∀ k ≤ n, 0 ≤ om n k - Ws r n k ∧ om n k - Ws r n k ≤ hs r k / (n : ℝ) ^ r * om n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction r with
  | zero => intro k _; rw [Ws, range_zero, sum_empty, hs_zero]; simp [om_nonneg]
  | succ r ih =>
    intro k
    induction k with
    | zero => intro _; rw [Ws_none, om_zero, hs_none]; simp
    | succ k ihk =>
      intro hk
      have hkn : (k : ℝ) < n := by exact_mod_cast hk
      obtain ⟨a1, a2⟩ := ihk (by omega)
      obtain ⟨b1, b2⟩ := ih (k + 1) hk
      have e1 : om n k = om n (k + 1) - k / n * om n (k + 1) := by
        have : (n : ℝ) - k ≠ 0 := by linarith
        rw [om_succ hk]; field_simp
      have e2 : om n (k + 1) - Ws (r + 1) n (k + 1) = (om n k - Ws (r + 1) n k) + k / n * (om n (k + 1) - Ws r n (k + 1)) := by
        rw [Ws_succ r n k hn, e1]; ring
      have p0 : (0 : ℝ) ≤ k / n := by positivity
      have m1 : om n k ≤ om n (k + 1) := by have := mul_nonneg p0 (om_nonneg n (k + 1)); linarith
      refine ⟨by rw [e2]; exact add_nonneg a1 (mul_nonneg p0 b1), ?_⟩
      have h0 := hs_nonneg (r + 1) k
      rw [e2, hs_succ]
      calc _ ≤ hs (r + 1) k / (n : ℝ) ^ (r + 1) * om n (k + 1) + k / n * (hs r (k + 1) / (n : ℝ) ^ r * om n (k + 1)) := by
            refine add_le_add (a2.trans ?_) (mul_le_mul_of_nonneg_left b2 p0)
            gcongr
        _ = _ := by rw [pow_succ]; field_simp

/-- The factor cut at δ n. -/
def chi (δ : ℝ) (n k : ℕ) : ℝ := if (k : ℝ) ≤ δ * n then om n k else 0

theorem weight {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) (hδ1 : δ ≤ 1 - 1 / q) (r : ℕ) (hr : 1 ≤ r) : ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 1 ≤ n →
    |chi δ n k - Ws r n k| ≤ c * (q * q) ^ k / (n : ℝ) ^ r := by
  obtain ⟨c1, c10, h1⟩ := poly_exp hq (2 * r)
  obtain ⟨c2, c20, h2⟩ := poly_exp (q := q * q) (by nlinarith) (2 * r + r)
  refine ⟨c1 + r * c2 / δ ^ r, by positivity, fun n k hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have q0 : 0 < q := by linarith
  rw [chi]
  split_ifs with h
  · have hk : k ≤ n := by
      have : (k : ℝ) ≤ n := by
        have : 0 < 1 / q := by positivity
        nlinarith
      exact_mod_cast this
    obtain ⟨a1, a2⟩ := om_taylor n hn r k hk
    have a3 := (om_bound hq hn k (h.trans (by gcongr))).1
    rw [abs_of_nonneg a1]
    calc _ ≤ hs r k / (n : ℝ) ^ r * om n k := a2
      _ ≤ (c1 * q ^ k) / (n : ℝ) ^ r * q ^ k := by
          have := om_nonneg n k
          gcongr
          exact (hs_le r k).trans (h1 k)
      _ = c1 * (q * q) ^ k / (n : ℝ) ^ r := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; have : 0 ≤ r * c2 / δ ^ r := by positivity
                  linarith
  · push Not at h
    have k1 : 1 ≤ k := by
      by_contra hc
      have : k = 0 := by omega
      subst this
      have : 0 < δ * n := by positivity
      simp at h; linarith
    have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
    have hd : 1 ≤ ((k : ℝ) / (δ * n)) ^ r := one_le_pow₀ (by rw [one_le_div (by positivity)]; exact h.le)
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have a1 : Ws r n k ≤ r * (k : ℝ) ^ (2 * r) := by
      rw [Ws]
      refine (sum_le_card_nsmul _ _ ((k : ℝ) ^ (2 * r)) fun i hi => ?_).trans (by simp)
      calc _ ≤ hs i k := div_le_self (hs_nonneg i k) (one_le_pow₀ n1)
        _ ≤ (k : ℝ) ^ (2 * i) := hs_le i k
        _ ≤ _ := pow_le_pow_right₀ k1' (by have := mem_range.mp hi; omega)
    have a0 : 0 ≤ Ws r n k := sum_nonneg fun i _ => by have := hs_nonneg i k; positivity
    rw [zero_sub, abs_neg, abs_of_nonneg a0]
    calc _ ≤ r * (k : ℝ) ^ (2 * r) * 1 := by rw [mul_one]; exact a1
      _ ≤ r * (k : ℝ) ^ (2 * r) * ((k : ℝ) / (δ * n)) ^ r := by gcongr
      _ = r * (k : ℝ) ^ (2 * r + r) / δ ^ r / (n : ℝ) ^ r := by rw [pow_add, div_pow, mul_pow]; field_simp
      _ ≤ r * (c2 * (q * q) ^ k) / δ ^ r / (n : ℝ) ^ r := by gcongr; exact h2 k
      _ = (r * c2 / δ ^ r) * (q * q) ^ k / (n : ℝ) ^ r := by ring
      _ ≤ _ := by gcongr; linarith

/-- The large degrees. -/
theorem large {l δ a : ℝ} (hl : 1 < l) (hδ : 0 < δ) (ha : 0 ≤ a) (d : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (x : ℕ → ℝ), 1 ≤ n →
    (∀ k ≤ n, |x k| * l ^ k ≤ Real.exp 1 * (n + 1) * Real.exp (a * √n)) →
    ∑ k ∈ (range (n + 1)).filter (fun k : ℕ => ¬ (k : ℝ) ≤ δ * n), |x k| ≤ c / (n : ℝ) ^ d := by
  have L0 : 0 < Real.log l := Real.log_pos hl
  set b := δ * Real.log l with hb
  have b0 : 0 < b := by positivity
  obtain ⟨c, c0, hc⟩ := poly_exp (q := Real.exp (b / 2)) (by rw [Real.one_lt_exp_iff]; positivity) (d + 2)
  refine ⟨Real.exp 1 * 4 * Real.exp (a ^ 2 / (2 * b)) * c, by positivity, fun n x hn hx => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l0 : 0 < l := by linarith
  have h1 : ∀ k ∈ (range (n + 1)).filter (fun k : ℕ => ¬ (k : ℝ) ≤ δ * n), |x k| ≤ Real.exp 1 * (n + 1) * Real.exp (a * √n) * Real.exp (-(b * n)) := by
    intro k hk
    obtain ⟨h2, h3⟩ := mem_filter.mp hk
    push Not at h3
    have h4 := hx k (by have := mem_range.mp h2; omega)
    have h5 : Real.exp (b * n) ≤ l ^ k := by
      rw [← Real.exp_log (pow_pos l0 k), Real.log_pow, Real.exp_le_exp, hb]
      calc _ = δ * n * Real.log l := by ring
        _ ≤ _ := by gcongr
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)).trans h4
  have h6 : a * √n ≤ a ^ 2 / (2 * b) + b / 2 * n := by
    have := Real.sq_sqrt hn'.le
    have h7 : 0 ≤ (a / √(2 * b) - √(b / 2) * √n) ^ 2 := sq_nonneg _
    have h8 : (√(2 * b)) ^ 2 = 2 * b := Real.sq_sqrt (by positivity)
    have h9 : (√(b / 2)) ^ 2 = b / 2 := Real.sq_sqrt (by positivity)
    have h10 : √(2 * b) = 2 * √(b / 2) := by
      rw [show 2 * b = 2 ^ 2 * (b / 2) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have h11 : 0 < √(b / 2) := Real.sqrt_pos.mpr (by positivity)
    rw [sub_sq, div_pow, mul_pow, h8, h9, this, h10] at h7
    have h12 : 2 * (a / (2 * √(b / 2))) * (√(b / 2) * √n) = a * √n := by field_simp
    rw [h12] at h7; linarith
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  have h13 : (#((range (n + 1)).filter (fun k : ℕ => ¬ (k : ℝ) ≤ δ * n)) : ℝ) ≤ n + 1 := by
    have := card_filter_le (range (n + 1)) (fun k : ℕ => ¬ (k : ℝ) ≤ δ * n)
    rw [card_range] at this; exact_mod_cast this
  have h14 : (n : ℝ) ^ (d + 2) * Real.exp (-(b / 2 * n)) ≤ c := by
    have := hc n
    rw [← Real.exp_nat_mul] at this
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    refine this.trans (le_of_eq ?_); congr 2; ring
  rw [nsmul_eq_mul, le_div_iff₀ (by positivity)]
  calc _ ≤ ((n : ℝ) + 1) * (Real.exp 1 * (n + 1) * Real.exp (a ^ 2 / (2 * b) + b / 2 * n) * Real.exp (-(b * n))) * (n : ℝ) ^ d := by gcongr
    _ = Real.exp 1 * ((n : ℝ) + 1) ^ 2 * Real.exp (a ^ 2 / (2 * b)) * ((n : ℝ) ^ d * Real.exp (-(b / 2 * n))) := by
        have : Real.exp (a ^ 2 / (2 * b) + b / 2 * n) * Real.exp (-(b * n)) = Real.exp (a ^ 2 / (2 * b)) * Real.exp (-(b / 2 * n)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc _ = ((n : ℝ) + 1) * (Real.exp 1 * (n + 1)) * (Real.exp (a ^ 2 / (2 * b) + b / 2 * n) * Real.exp (-(b * n))) * (n : ℝ) ^ d := by ring
          _ = _ := by rw [this]; ring
    _ ≤ Real.exp 1 * (4 * (n : ℝ) ^ 2) * Real.exp (a ^ 2 / (2 * b)) * ((n : ℝ) ^ d * Real.exp (-(b / 2 * n))) := by gcongr; nlinarith
    _ = Real.exp 1 * 4 * Real.exp (a ^ 2 / (2 * b)) * ((n : ℝ) ^ (d + 2) * Real.exp (-(b / 2 * n))) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr

end DiagonalOrders
