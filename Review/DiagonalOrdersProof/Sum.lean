module

public import Review.DiagonalOrdersProof.Weight
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! # Summation over the degrees and the orders -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalOrders
open Finset DiagonalExpansion
open scoped Nat

theorem chi_zero {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {n k : ℕ} (hk : n < k) : chi δ n k = 0 := by
  rw [chi, if_neg]
  push Not
  have : (n : ℝ) < k := by exact_mod_cast hk
  have n0 : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem chi_none {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : chi δ n 0 = 1 := by
  rw [chi, if_pos (by push_cast; positivity), om_zero]

/-- One series: the cut factor against its expansion. -/
theorem one_series {q δ c : ℝ} (hq : 1 < q) (hδ : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c) {r n : ℕ}
    (hw : ∀ k : ℕ, |chi δ n k - Ws (r + 1) n k| ≤ c * (q * q) ^ k / (n : ℝ) ^ (r + 1)) {F F' : PowerSeries ℝ} {e : ℝ}
    (hF : ∀ k, 1 ≤ k → PowerSeries.coeff k F = PowerSeries.coeff k F') (hB : Bd (q * q) F' e) :
    |∑ k ∈ range (n + 1), chi δ n k * PowerSeries.coeff k F - ∑' k, Ws (r + 1) n k * PowerSeries.coeff k F| ≤ c / (n : ℝ) ^ (r + 1) * e := by
  have q0 : 0 ≤ q * q := by positivity
  have S1 := hB.summable' q0
  have e1 : ∀ k, (chi δ n k - Ws (r + 1) n k) * PowerSeries.coeff k F = (chi δ n k - Ws (r + 1) n k) * PowerSeries.coeff k F' := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [chi_none hδ, Ws_none]; simp
    · rw [hF k hk]
  have b1 : ∀ k, ‖(chi δ n k - Ws (r + 1) n k) * PowerSeries.coeff k F‖ ≤ c / (n : ℝ) ^ (r + 1) * (|PowerSeries.coeff k F'| * (q * q) ^ k) := by
    intro k
    rw [e1, Real.norm_eq_abs, abs_mul]
    calc _ ≤ c * (q * q) ^ k / (n : ℝ) ^ (r + 1) * |PowerSeries.coeff k F'| := mul_le_mul_of_nonneg_right (hw k) (abs_nonneg _)
      _ = _ := by ring
  have S2 : Summable fun k => (chi δ n k - Ws (r + 1) n k) * PowerSeries.coeff k F := Summable.of_norm_bounded (S1.mul_left _) b1
  have z : ∀ k ∉ range (n + 1), chi δ n k * PowerSeries.coeff k F = 0 := fun k hk => by
    rw [chi_zero hδ hδ1 (by simpa using hk), zero_mul]
  have S3 : Summable fun k => chi δ n k * PowerSeries.coeff k F := summable_of_ne_finset_zero z
  have S4 : Summable fun k => Ws (r + 1) n k * PowerSeries.coeff k F := by
    refine (S3.sub S2).congr fun k => ?_
    ring
  have e0 : ∑' k, chi δ n k * PowerSeries.coeff k F = ∑ k ∈ range (n + 1), chi δ n k * PowerSeries.coeff k F := tsum_eq_sum z
  rw [← e0, ← S3.tsum_sub S4]
  simp only [← sub_mul]
  have h1 := tsum_of_norm_bounded (S1.mul_left (c / (n : ℝ) ^ (r + 1))).hasSum b1
  rw [Real.norm_eq_abs, tsum_mul_left] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hB.tsum_le q0) (by positivity))

/-- The orders above l. -/
theorem high_orders {C δ : ℝ} (hC : 0 ≤ C) (hδC : δ * C ≤ 1 / 2) (l : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ K : ℕ, (K : ℝ) ≤ δ * n →
    ∑ j ∈ Ico (l + 1) (K + 1), (C * j / n) ^ j ≤ c / (n : ℝ) ^ (l + 1) := by
  have S := summable_pow_mul_geometric_of_norm_lt_one (l + 1) (r := (1 / 2 : ℝ)) (by norm_num)
  set s := ∑' j : ℕ, (j : ℝ) ^ (l + 1) * (1 / 2) ^ j with hs
  have s0 : 0 ≤ s := tsum_nonneg fun j => by positivity
  refine ⟨(2 * C) ^ (l + 1) * s + 1, by positivity, fun n hn K hK => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ j ∈ Ico (l + 1) (K + 1), (C * j / n) ^ j ≤ (2 * C) ^ (l + 1) / (n : ℝ) ^ (l + 1) * ((j : ℝ) ^ (l + 1) * (1 / 2) ^ j) := by
    intro j hj
    obtain ⟨h2, h3⟩ := mem_Ico.mp hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
    set j := l + 1 + i with hj'
    have h4 : C * j / n ≤ 1 / 2 := by
      have : (j : ℝ) ≤ K := by exact_mod_cast (by omega : j ≤ K)
      rw [div_le_iff₀ hn']
      calc _ ≤ C * (δ * n) := by gcongr; linarith
        _ = δ * C * n := by ring
        _ ≤ _ := by gcongr
    have h5 : (0 : ℝ) ≤ C * j / n := by positivity
    calc (C * j / n) ^ j = (C * j / n) ^ (l + 1) * (C * j / n) ^ i := by rw [← pow_add]
      _ ≤ (C * j / n) ^ (l + 1) * (1 / 2) ^ i := by gcongr
      _ = _ := by rw [div_pow, mul_pow, mul_pow, show (1 / 2 : ℝ) ^ j = (1 / 2) ^ (l + 1) * (1 / 2) ^ i by rw [← pow_add], one_div, inv_pow 2 (l + 1)]; field_simp
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have h6 : ∑ j ∈ Ico (l + 1) (K + 1), ((j : ℝ) ^ (l + 1) * (1 / 2) ^ j) ≤ s := S.sum_le_tsum _ (fun j _ => by positivity)
  calc _ ≤ (2 * C) ^ (l + 1) / (n : ℝ) ^ (l + 1) * s := by gcongr
    _ = ((2 * C) ^ (l + 1) * s) / (n : ℝ) ^ (l + 1) := by ring
    _ ≤ _ := by gcongr; linarith

theorem sum_all {q δ a C b : ℝ} (hq : 1 < q) (hδ : 0 < δ) (hδ1 : δ ≤ 1 - 1 / q) (ha : 0 ≤ a) (hC : 0 ≤ C) (hδC : δ * C ≤ 1 / 2) (hb : 0 ≤ b) (l : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ) (p : ℕ → ℝ) (F : ℕ → PowerSeries ℝ), 1 ≤ n → 1 ≤ m →
      (∀ k ≤ n, p k = PowerSeries.coeff k (∑ j ∈ range (k + 1), F j)) → (∀ j k, k < j → PowerSeries.coeff k (F j) = 0) →
      Bd (q * q) (F 0 - 1) (b * (m / n)) → (∀ j, 1 ≤ j → Bd (q * q) (F j) (b * (m / n * (C * j / n) ^ j))) →
      (∀ k ≤ n, |om n k * p k| * (q * q) ^ k ≤ Real.exp 1 * (n + 1) * Real.exp (a * √n)) →
      |∑ k ∈ range (n + 1), om n k * p k - ∑ j ∈ range (l + 1), ∑' k, Ws (l + 1 - j) n k * PowerSeries.coeff k (F j)| ≤ c * m / (n : ℝ) ^ (l + 2) := by
  have qq1 : 1 < q * q := by nlinarith
  have q0 : 0 < q := by linarith
  have δ1 : δ < 1 := by have : 0 < 1 / q := by positivity
                        linarith
  choose cw cw0 hcw using fun r : ℕ => weight hq hδ hδ1 (r + 1) (by omega)
  obtain ⟨c2, c20, hc2⟩ := high_orders hC hδC l
  obtain ⟨c3, c30, hc3⟩ := large qq1 hδ ha (l + 2)
  set c1 := ∑ j ∈ range (l + 1), cw (l - j) * (b * (C * j) ^ j) with hc1
  have c10 : 0 ≤ c1 := sum_nonneg fun j _ => by have := cw0 (l - j); positivity
  refine ⟨c1 + b * c2 + c3, by positivity, fun n m p F hn hm hp hF h0 hj ht => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have p0 : ∀ k, k ≤ n → 0 ≤ chi δ n k := fun k _ => by rw [chi]; split_ifs; exacts [om_nonneg n k, le_rfl]
  -- large degrees
  have s1 : ∑ k ∈ range (n + 1), om n k * p k = ∑ k ∈ range (n + 1), chi δ n k * p k +
      ∑ k ∈ (range (n + 1)).filter (fun k : ℕ => ¬ (k : ℝ) ≤ δ * n), om n k * p k := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [chi]; split_ifs <;> simp
  have t1 : |∑ k ∈ (range (n + 1)).filter (fun k : ℕ => ¬ (k : ℝ) ≤ δ * n), om n k * p k| ≤ c3 / (n : ℝ) ^ (l + 2) :=
    (abs_sum_le_sum_abs _ _).trans (hc3 n (fun k => om n k * p k) hn ht)
  -- splitting the orders
  have s2 : ∀ k ∈ range (n + 1), chi δ n k * p k = ∑ j ∈ range (l + 1), chi δ n k * PowerSeries.coeff k (F j) +
      ∑ j ∈ Ico (l + 1) (k + 1), chi δ n k * PowerSeries.coeff k (F j) := by
    intro k hk
    rw [hp k (by have := mem_range.mp hk; omega), map_sum, ← mul_sum, ← mul_sum, ← mul_add]
    congr 1
    rcases le_or_gt (l + 1) (k + 1) with h | h
    · rw [sum_range_add_sum_Ico _ h]
    · rw [Ico_eq_empty (by omega), sum_empty, add_zero]
      refine sum_subset (range_mono h.le) fun j _ hj' => hF j k (by simpa using hj')
  set K := ⌊δ * n⌋₊ with hK
  have hK' : (K : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  have t2 : |∑ k ∈ range (n + 1), ∑ j ∈ Ico (l + 1) (k + 1), chi δ n k * PowerSeries.coeff k (F j)| ≤ b * (m / n) * (c2 / (n : ℝ) ^ (l + 1)) := by
    have u1 : ∀ k ∈ range (n + 1), |∑ j ∈ Ico (l + 1) (k + 1), chi δ n k * PowerSeries.coeff k (F j)| ≤
        ∑ j ∈ Ico (l + 1) (K + 1), |PowerSeries.coeff k (F j)| * (q * q) ^ k := by
      intro k hk
      by_cases h : (k : ℝ) ≤ δ * n
      · have hkK : k ≤ K := Nat.le_floor h
        have u2 : chi δ n k ≤ (q * q) ^ k := by
          rw [chi, if_pos h]
          exact (om_bound hq hn k (h.trans (by gcongr))).1.trans (pow_le_pow_left₀ q0.le (by nlinarith) k)
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) fun _ _ _ => by positivity))
        rw [abs_mul, abs_of_nonneg (p0 k (by have := mem_range.mp hk; omega)), mul_comm]
        gcongr
      · rw [chi, if_neg h]; simp only [zero_mul, sum_const_zero, abs_zero]; positivity
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum u1).trans ?_)
    rw [sum_comm]
    calc _ ≤ ∑ j ∈ Ico (l + 1) (K + 1), b * (m / n * (C * j / n) ^ j) := by
          refine sum_le_sum fun j hj' => ?_
          exact hj j (by have := mem_Ico.mp hj'; omega) n
      _ = b * (m / n) * ∑ j ∈ Ico (l + 1) (K + 1), (C * j / n) ^ j := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := by gcongr; exact hc2 n hn K hK'
  -- the orders up to l
  have t3 : ∀ j ∈ range (l + 1), |∑ k ∈ range (n + 1), chi δ n k * PowerSeries.coeff k (F j) - ∑' k, Ws (l + 1 - j) n k * PowerSeries.coeff k (F j)| ≤
      cw (l - j) * (b * (C * j) ^ j) * (m / (n : ℝ) ^ (l + 2)) := by
    intro j hj'
    have hjl : j ≤ l := by have := mem_range.mp hj'; omega
    rw [show l + 1 - j = l - j + 1 by omega]
    have hw := fun k => hcw (l - j) n k hn
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · refine (one_series hq hδ δ1 (cw0 _) hw (F' := F 0 - 1) (fun k hk => ?_) h0).trans (le_of_eq ?_)
      · rw [map_sub, PowerSeries.coeff_one, if_neg (by omega), sub_zero]
      · rw [Nat.sub_zero, pow_succ _ (l + 1), pow_zero]; field_simp
    · refine (one_series hq hδ δ1 (cw0 _) hw (F' := F j) (fun k hk => rfl) (hj j h1)).trans (le_of_eq ?_)
      have : (n : ℝ) ^ (l + 2) = (n : ℝ) ^ (l - j + 1) * n * (n : ℝ) ^ j := by rw [← pow_succ, ← pow_add]; congr 1; omega
      rw [this, div_pow]; field_simp
  rw [s1, sum_congr rfl s2, sum_add_distrib, sum_comm]
  set X := ∑ k ∈ range (n + 1), ∑ j ∈ Ico (l + 1) (k + 1), chi δ n k * PowerSeries.coeff k (F j)
  set Y := ∑ k ∈ (range (n + 1)).filter (fun k : ℕ => ¬ (k : ℝ) ≤ δ * n), om n k * p k
  have t4 : |∑ j ∈ range (l + 1), ∑ k ∈ range (n + 1), chi δ n k * PowerSeries.coeff k (F j) -
      ∑ j ∈ range (l + 1), ∑' k, Ws (l + 1 - j) n k * PowerSeries.coeff k (F j)| ≤ c1 * (m / (n : ℝ) ^ (l + 2)) := by
    rw [← sum_sub_distrib, hc1, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum t3)
  have t5 : c3 / (n : ℝ) ^ (l + 2) ≤ c3 * m / (n : ℝ) ^ (l + 2) := by gcongr; nlinarith
  have e1 : b * (m / n) * (c2 / (n : ℝ) ^ (l + 1)) = b * c2 * m / (n : ℝ) ^ (l + 2) := by rw [pow_succ _ (l + 1)]; field_simp
  rw [e1] at t2
  have e2 : ∀ P Z : ℝ, P + X + Y - Z = (P - Z) + X + Y := fun P Z => by ring
  rw [e2]
  refine (abs_add_three _ _ _).trans ?_
  have e3 : (c1 + b * c2 + c3) * m / (n : ℝ) ^ (l + 2) = c1 * (m / (n : ℝ) ^ (l + 2)) + b * c2 * m / (n : ℝ) ^ (l + 2) + c3 * m / (n : ℝ) ^ (l + 2) := by ring
  rw [e3]
  linarith

end DiagonalOrders
