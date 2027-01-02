module

public import Review.DiagonalExpansionProof.Divide
public import Review.DiagonalExpansionProof.Matchings
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! # Evaluation at z = 1, and the factor n^k (n-k)! / n! -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset
open scoped Nat

/-- All truncated norms are at most c. -/
def Bd (l : ℝ) (f : PowerSeries ℝ) (c : ℝ) : Prop := ∀ K, nrm K l f ≤ c

variable {l : ℝ} {f g : PowerSeries ℝ} {c d : ℝ}

theorem Bd.nonneg (hl : 0 ≤ l) (hf : Bd l f c) : 0 ≤ c := (nrm_nonneg (K := 0) hl f).trans (hf 0)

theorem Bd.summable' (hl : 0 ≤ l) (hf : Bd l f c) : Summable fun k => |PowerSeries.coeff k f| * l ^ k :=
  summable_of_sum_range_le (c := c) (fun k => by positivity) fun N => by
    cases N with
    | zero => simpa using hf.nonneg hl
    | succ N => exact hf N

theorem Bd.tsum_le (hl : 0 ≤ l) (hf : Bd l f c) : ∑' k, |PowerSeries.coeff k f| * l ^ k ≤ c :=
  Real.tsum_le_of_sum_range_le (fun k => by positivity) fun N => by
    cases N with
    | zero => simpa using hf.nonneg hl
    | succ N => exact hf N

theorem Bd.abs (hl : 1 ≤ l) (hf : Bd l f c) : Summable fun k => |PowerSeries.coeff k f| :=
  Summable.of_nonneg_of_le (fun k => abs_nonneg _)
    (fun k => le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hl)) (hf.summable' (by linarith))

theorem Bd.summable (hl : 1 ≤ l) (hf : Bd l f c) : Summable fun k => PowerSeries.coeff k f := (hf.abs hl).of_abs

/-- The value at 1. -/
def ev (f : PowerSeries ℝ) : ℝ := ∑' k, PowerSeries.coeff k f

theorem ev_le (hl : 1 ≤ l) (hf : Bd l f c) : |ev f| ≤ c := by
  have h1 : |ev f| ≤ ∑' k, |PowerSeries.coeff k f| := by
    have := norm_tsum_le_tsum_norm (f := fun k => PowerSeries.coeff k f) (by simpa using hf.abs hl)
    simpa [ev] using this
  refine h1.trans (((hf.abs hl).tsum_le_tsum (fun k => ?_) (hf.summable' (by linarith))).trans (hf.tsum_le (by linarith)))
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hl)

theorem Bd.mul (hl : 0 ≤ l) (hf : Bd l f c) (hg : Bd l g d) : Bd l (f * g) (c * d) := fun K =>
  (nrm_mul hl f g).trans (mul_le_mul (hf K) (hg K) (nrm_nonneg hl _) (hf.nonneg hl))

theorem Bd.add (hl : 0 ≤ l) (hf : Bd l f c) (hg : Bd l g d) : Bd l (f + g) (c + d) := fun K => nadd2 hl (hf K) (hg K)

theorem Bd.sub (hl : 0 ≤ l) (hf : Bd l f c) (hg : Bd l g d) : Bd l (f - g) (c + d) := fun K =>
  (nrm_sub hl f g).trans (add_le_add (hf K) (hg K))

theorem Bd.smul (a : ℝ) (hf : Bd l f c) : Bd l (a • f) (|a| * c) := fun K => by
  rw [nrm_smul]; exact mul_le_mul_of_nonneg_left (hf K) (abs_nonneg _)

theorem Bd.sum (hl : 0 ≤ l) {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Bd l (f i) (c i)) :
    Bd l (∑ i ∈ s, f i) (∑ i ∈ s, c i) := fun K => (nrm_sum hl s f).trans (sum_le_sum fun i hi => hf i hi K)

theorem ev_mul (hl : 1 ≤ l) (hf : Bd l f c) (hg : Bd l g d) : ev (f * g) = ev f * ev g := by
  rw [ev, ev, ev, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (by simpa using hf.abs hl) (by simpa using hg.abs hl)]
  exact tsum_congr fun k => PowerSeries.coeff_mul _ _ _

theorem ev_add (hl : 1 ≤ l) (hf : Bd l f c) (hg : Bd l g d) : ev (f + g) = ev f + ev g := by
  rw [ev, ev, ev, ← (hf.summable hl).tsum_add (hg.summable hl)]
  exact tsum_congr fun k => map_add _ _ _

theorem ev_smul (a : ℝ) (f : PowerSeries ℝ) : ev (a • f) = a * ev f := by
  rw [ev, ev, ← tsum_mul_left]
  exact tsum_congr fun k => by rw [map_smul, smul_eq_mul]

theorem ev_sum (hl : 1 ≤ l) {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Bd l (f i) (c i)) :
    ev (∑ i ∈ s, f i) = ∑ i ∈ s, ev (f i) := by
  rw [ev, tsum_congr fun k => map_sum _ _ _, Summable.tsum_finsetSum fun i hi => (hf i hi).summable hl]; rfl

theorem ev_one : ev 1 = 1 := by
  rw [ev, tsum_eq_single 0 (fun k hk => by rw [PowerSeries.coeff_one, if_neg hk])]; simp

theorem Bd.one : Bd l 1 1 := fun K => le_of_eq nrm_one

theorem Bd.D {q : ℝ} (hq : 1 < q) : ∃ c0 : ℝ, 0 < c0 ∧ ∀ (f : PowerSeries ℝ) (c : ℝ), Bd (q * q) f c → Bd q (D f) (c0 * c) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := q⁻¹) (by rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hq)
  obtain ⟨a, ha⟩ := h.bddAbove_range
  have q0 : 0 < q := by linarith
  refine ⟨max a 1, by positivity, fun f c hf K => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf K) (by positivity))
  rw [nrm, nrm, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h1 : (k : ℝ) ^ 1 * q⁻¹ ^ k ≤ a := ha ⟨k, rfl⟩
  have h2 : 0 < q ^ k := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ h2, pow_one] at h1
  have h3 : (k : ℝ) ≤ max a 1 * q ^ k := h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2.le)
  rw [coeff_D, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k), mul_pow]
  calc _ = k * (|PowerSeries.coeff k f| * q ^ k) := by ring
    _ ≤ max a 1 * q ^ k * (|PowerSeries.coeff k f| * q ^ k) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

/-! ## The factor -/

theorem poly_exp {q : ℝ} (hq : 1 < q) (a : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, (k : ℝ) ^ a ≤ c * q ^ k := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one a (r := q⁻¹) (by rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hq)
  obtain ⟨c, hc⟩ := h.bddAbove_range
  refine ⟨max c 1, by positivity, fun k => ?_⟩
  have h1 : (k : ℝ) ^ a * q⁻¹ ^ k ≤ c := hc ⟨k, rfl⟩
  have h2 : 0 < q ^ k := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2.le)

theorem om_zero (n : ℕ) : om n 0 = 1 := by
  rw [om, pow_zero, one_mul, Nat.sub_zero, div_self (by positivity)]

theorem om_succ {n k : ℕ} (hk : k < n) : om n (k + 1) = om n k * (n / (n - k)) := by
  have h1 : (n - k)! = (n - k) * (n - (k + 1))! := by
    rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
  have h2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk.le
  have h3 : (0 : ℝ) < (n : ℝ) - k := by rw [← h2]; exact_mod_cast Nat.sub_pos_of_lt hk
  rw [om, om, h1]; push_cast; rw [h2, pow_succ]; field_simp

theorem om_nonneg (n k : ℕ) : 0 ≤ om n k := by rw [om]; positivity

/-- n^k (n-k)!/n! = 1 + k(k-1)/(2n) + O(k^4 q^k / n^2) for k ≤ (1 - 1/q) n. -/
theorem om_bound {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : (k : ℝ) ≤ (1 - 1 / q) * n →
    om n k ≤ q ^ k ∧ 0 ≤ om n k - 1 ∧ om n k - 1 ≤ q ^ k * k ^ 2 / n ∧ 0 ≤ om n k - 1 - k * (k - 1) / (2 * n) ∧
      om n k - 1 - k * (k - 1) / (2 * n) ≤ 2 * k ^ 4 / n ^ 2 * q ^ k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have q0 : 0 < q := by linarith
  induction k with
  | zero => intro _; rw [om_zero]; norm_num
  | succ k ih =>
    intro hk
    push_cast at hk ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by linarith)
    have hkn : (k : ℝ) < n := by
      have : 0 < 1 / q * n := by positivity
      nlinarith
    have hd : 0 < (n : ℝ) - k := by linarith
    have hkn' : k < n := by exact_mod_cast hkn
    have k0 : (0 : ℝ) ≤ k := by positivity
    have qk : 1 ≤ q ^ k := one_le_pow₀ hq.le
    -- n / (n - k) ≤ q
    have r1 : (n : ℝ) / (n - k) ≤ q := by
      rw [div_le_iff₀ hd]
      have : q * ((k : ℝ) + 1) ≤ q * ((1 - 1 / q) * n) := mul_le_mul_of_nonneg_left hk q0.le
      have e : q * ((1 - 1 / q) * n) = (q - 1) * n := by field_simp
      rw [e] at this; nlinarith
    have r2 : (k : ℝ) / (n - k) ≤ k / n * q := by
      calc _ = (k : ℝ) / n * ((n : ℝ) / (n - k)) := by rw [div_mul_div_comm, div_eq_div_iff hd.ne' (mul_pos hn' hd).ne']; ring
        _ ≤ _ := by gcongr
    have r3 : (n : ℝ) / (n - k) = 1 + k / (n - k) := by field_simp; ring
    have r0 : 0 ≤ (k : ℝ) / (n - k) := by positivity
    have om0 := om_nonneg n k
    have e1 : om n (k + 1) = om n k + om n k * (k / (n - k)) := by rw [om_succ hkn', r3]; ring
    have p1 : om n k * (k / (n - k)) ≤ q ^ k * (k / n * q) := mul_le_mul h1 r2 r0 (by positivity)
    have qs : q ^ k ≤ q ^ (k + 1) := pow_le_pow_right₀ hq.le (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [om_succ hkn', pow_succ q k]; exact mul_le_mul h1 r1 (by positivity) (by positivity)
    · rw [e1]; have := mul_nonneg om0 r0; linarith
    · rw [e1]
      calc _ ≤ q ^ k * k ^ 2 / n + q ^ k * (k / n * q) := by linarith
        _ ≤ q ^ (k + 1) * k ^ 2 / n + q ^ k * (k / n * q) := by gcongr <;> linarith
        _ = q ^ (k + 1) * (k ^ 2 + k) / n := by rw [pow_succ q k]; field_simp
        _ ≤ _ := by gcongr; nlinarith
    · have : (k : ℝ) / n ≤ om n k * (k / (n - k)) := by
        have a1 : (k : ℝ) / n ≤ k / (n - k) := by gcongr; linarith
        have a2 : 1 * (k / (n - k)) ≤ om n k * ((k : ℝ) / (n - k)) := mul_le_mul_of_nonneg_right (by linarith) r0
        linarith
      rw [e1]
      have e2 : ((k : ℝ) + 1) * (k + 1 - 1) / (2 * n) = k * (k - 1) / (2 * n) + k / n := by field_simp; ring
      rw [e2]; linarith
    · have e2 : ((k : ℝ) + 1) * (k + 1 - 1) / (2 * n) = k * (k - 1) / (2 * n) + k / n := by field_simp; ring
      have e3 : om n k * (k / (n - k)) - k / n = (om n k - 1) * (k / (n - k)) + k / n * (k / (n - k)) := by field_simp; ring
      have a1 : (om n k - 1) * (k / (n - k)) ≤ (q ^ k * k ^ 2 / n) * (k / n * q) := mul_le_mul h3 r2 r0 (by positivity)
      have a2 : (k : ℝ) / n * (k / (n - k)) ≤ k / n * (k / n * q) := mul_le_mul_of_nonneg_left r2 (by positivity)
      rw [e1, e2]
      have a3 : (k : ℝ) / n * (k / n * q) ≤ q ^ (k + 1) * k ^ 2 / n ^ 2 := by
        calc _ = 1 * q * k ^ 2 / n ^ 2 := by field_simp
          _ ≤ q ^ k * q * k ^ 2 / n ^ 2 := by gcongr
          _ = _ := by rw [pow_succ q k]
      calc _ = (om n k - 1 - k * (k - 1) / (2 * n)) + (om n k * (k / (n - k)) - k / n) := by ring
        _ ≤ 2 * k ^ 4 / n ^ 2 * q ^ k + ((q ^ k * k ^ 2 / n) * (k / n * q) + q ^ (k + 1) * k ^ 2 / n ^ 2) := by rw [e3]; linarith
        _ ≤ 2 * k ^ 4 / n ^ 2 * q ^ (k + 1) + ((q ^ k * k ^ 2 / n) * (k / n * q) + q ^ (k + 1) * k ^ 2 / n ^ 2) := by gcongr <;> linarith
        _ = (2 * k ^ 4 + k ^ 3 + k ^ 2) / n ^ 2 * q ^ (k + 1) := by rw [pow_succ q k]; field_simp; ring
        _ ≤ _ := by gcongr; nlinarith [pow_nonneg k0 3, pow_nonneg k0 2]

/-! ## The sum over the degrees -/

/-- 1 + k (k - 1) / (2 n). -/
def wk (n k : ℕ) : ℝ := 1 + k * (k - 1) / (2 * n)

theorem assemble {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) (hδ1 : δ ≤ 1 - 1 / q) (a : ℝ) (ha : 0 ≤ a) : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n →
    ∀ (p : ℕ → ℝ) (H : PowerSeries ℝ) (e h : ℝ), PowerSeries.coeff 0 H = 1 →
      (∀ K : ℕ, (K : ℝ) ≤ δ * n → ∑ k ∈ range (K + 1), |p k - PowerSeries.coeff k H| * (q * q) ^ k ≤ e) →
      Bd (q * q) (H - 1) h →
      (∀ k ≤ n, |om n k * p k| * (q * q) ^ k ≤ Real.exp 1 * (n + 1) * Real.exp (a * √n)) →
      Summable (fun k => wk n k * PowerSeries.coeff k H) ∧
      |∑ k ∈ range (n + 1), om n k * p k - ∑' k, wk n k * PowerSeries.coeff k H| ≤ e + c * h / n ^ 2 + c / n ^ 3 := by
  obtain ⟨c2, c20, hc2⟩ := poly_exp hq 4
  have q0 : 0 < q := by linarith
  have qq1 : 1 < q * q := by nlinarith
  set L := Real.log (q * q) with hL
  have L0 : 0 < L := Real.log_pos qq1
  -- the constant of the tail
  set b := δ * L with hb
  have b0 : 0 < b := by positivity
  set c3 := 2 * Real.exp 1 * Real.exp (a ^ 2 / (2 * b)) * (120 * (2 / b) ^ 5) with hc3
  have c30 : 0 < c3 := by positivity
  set c4 := 2 * c2 * (1 + 1 / δ ^ 2) with hc4
  have c40 : 0 < c4 := by positivity
  refine ⟨c3 + c4, by positivity, ?_⟩
  intro n hn p H e h H0 hp hH ht
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ h := hH.nonneg (by positivity)
  set K := ⌊δ * n⌋₊ with hK
  have hK1 : (K : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  have hK2 : ∀ k : ℕ, K < k → δ * n < k := fun k hk => (Nat.floor_lt (by positivity)).mp hk
  have δ1 : δ < 1 := by have : 0 < 1 / q := by positivity
                        linarith
  have Kn : K ≤ n := by
    have : (K : ℝ) ≤ n := hK1.trans (by nlinarith)
    exact_mod_cast this
  -- coefficients of H - 1
  have cH : ∀ k, k ≠ 0 → PowerSeries.coeff k (H - 1) = PowerSeries.coeff k H := fun k hk => by
    rw [map_sub, PowerSeries.coeff_one, if_neg hk, sub_zero]
  have S1 := hH.summable' (by positivity : 0 ≤ q * q)
  have k4 : ∀ k : ℕ, (k : ℝ) ^ 4 * q ^ k ≤ c2 * (q * q) ^ k := fun k => by
    rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hc2 k) (by positivity)
  have q1 : ∀ k : ℕ, (1 : ℝ) ≤ q ^ k := fun k => one_le_pow₀ hq.le
  have wb : ∀ k : ℕ, 1 ≤ k → |wk n k| ≤ 2 * k ^ 2 := by
    intro k hk
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : 0 ≤ (k : ℝ) * (k - 1) := by nlinarith
    rw [wk, abs_of_nonneg (by positivity)]
    have : (k : ℝ) * (k - 1) / (2 * n) ≤ k * (k - 1) := div_le_self this (by linarith)
    nlinarith
  have Sw : Summable fun k => wk n k * PowerSeries.coeff k H := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun k => 2 * c2 * (|PowerSeries.coeff k (H - 1)| * (q * q) ^ k)) (S1.mul_left _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [Real.norm_eq_abs, abs_mul, cH k (by omega)]
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have a1 : (k : ℝ) ^ 2 ≤ k ^ 4 := pow_le_pow_right₀ k1 (by norm_num)
    have a2 : (k : ℝ) ^ 4 ≤ k ^ 4 * q ^ k := le_mul_of_one_le_right (by positivity) (q1 k)
    have a3 : |wk n k| ≤ 2 * (c2 * (q * q) ^ k) := by linarith [wb k hk, k4 k]
    calc _ ≤ 2 * (c2 * (q * q) ^ k) * |PowerSeries.coeff k H| := mul_le_mul_of_nonneg_right a3 (abs_nonneg _)
      _ = _ := by ring
  refine ⟨Sw, ?_⟩
  -- the difference of the weights
  set dd : ℕ → ℝ := fun k => if k ≤ K then om n k - wk n k else -wk n k with hdd
  have db : ∀ k, |dd k * PowerSeries.coeff k H| ≤ c4 / n ^ 2 * (|PowerSeries.coeff k (H - 1)| * (q * q) ^ k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : dd 0 = 0 := by simp [hdd, wk, om_zero]
      rw [this]; simp; positivity
    · rw [abs_mul, cH k (by omega)]
      have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      suffices hs : |dd k| ≤ c4 / n ^ 2 * (q * q) ^ k by
        calc _ ≤ c4 / n ^ 2 * (q * q) ^ k * |PowerSeries.coeff k H| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
          _ = _ := by ring
      by_cases hkK : k ≤ K
      · have hk' : (k : ℝ) ≤ δ * n := le_trans (by exact_mod_cast hkK) hK1
        obtain ⟨-, -, -, o1, o2⟩ := om_bound hq hn k (hk'.trans (by gcongr))
        have e1 : dd k = om n k - 1 - k * (k - 1) / (2 * n) := by rw [hdd]; simp only [if_pos hkK, wk]; ring
        rw [e1, abs_of_nonneg o1]
        calc _ ≤ 2 * k ^ 4 / n ^ 2 * q ^ k := o2
          _ = 2 / n ^ 2 * (k ^ 4 * q ^ k) := by ring
          _ ≤ 2 / n ^ 2 * (c2 * (q * q) ^ k) := mul_le_mul_of_nonneg_left (k4 k) (by positivity)
          _ = 2 * c2 * 1 / n ^ 2 * (q * q) ^ k := by ring
          _ ≤ _ := by rw [hc4]; gcongr; have : 0 < 1 / δ ^ 2 := by positivity
                      linarith
      · have hk' := hK2 k (by omega)
        have e1 : dd k = -wk n k := by rw [hdd]; simp only [if_neg hkK]
        rw [e1, abs_neg]
        have a0 : 1 ≤ (k : ℝ) ^ 2 / (δ * n) ^ 2 := by rw [one_le_div (by positivity)]; gcongr
        calc _ ≤ 2 * (k : ℝ) ^ 2 * 1 := by rw [mul_one]; exact wb k hk
          _ ≤ 2 * k ^ 2 * (k ^ 2 / (δ * n) ^ 2) := by gcongr
          _ = 2 * (1 / δ ^ 2) / n ^ 2 * k ^ 4 := by field_simp
          _ ≤ 2 * (1 / δ ^ 2) / n ^ 2 * (k ^ 4 * q ^ k) := by gcongr; exact le_mul_of_one_le_right (by positivity) (q1 k)
          _ ≤ 2 * (1 / δ ^ 2) / n ^ 2 * (c2 * (q * q) ^ k) := mul_le_mul_of_nonneg_left (k4 k) (by positivity)
          _ = 2 * c2 * (1 / δ ^ 2) / n ^ 2 * (q * q) ^ k := by ring
          _ ≤ _ := by rw [hc4]; gcongr; linarith
  have Sd : Summable fun k => dd k * PowerSeries.coeff k H :=
    Summable.of_norm_bounded (S1.mul_left (c4 / n ^ 2)) (fun k => by rw [Real.norm_eq_abs]; exact db k)
  have dsum : |∑' k, dd k * PowerSeries.coeff k H| ≤ c4 * h / n ^ 2 := by
    have := tsum_of_norm_bounded (S1.mul_left (c4 / n ^ 2)).hasSum (fun k => by rw [Real.norm_eq_abs]; exact db k)
    rw [Real.norm_eq_abs, tsum_mul_left] at this
    refine this.trans ?_
    calc _ ≤ c4 / n ^ 2 * h := by gcongr; exact hH.tsum_le (by positivity)
      _ = _ := by ring
  -- the split of the sums
  have e1 : ∑' k, dd k * PowerSeries.coeff k H = ∑ k ∈ range (K + 1), om n k * PowerSeries.coeff k H - ∑' k, wk n k * PowerSeries.coeff k H := by
    have a1 : ∀ k, dd k * PowerSeries.coeff k H = (if k ∈ range (K + 1) then om n k * PowerSeries.coeff k H else 0) - wk n k * PowerSeries.coeff k H := by
      intro k; simp only [hdd, mem_range, Nat.lt_succ_iff]; split_ifs <;> ring
    rw [tsum_congr a1, Summable.tsum_sub (summable_of_ne_finset_zero (s := range (K + 1)) fun k hk => if_neg hk) Sw]
    congr 1
    rw [tsum_eq_sum (s := range (K + 1)) fun k hk => if_neg hk]
    exact sum_congr rfl fun k hk => if_pos hk
  have e2 : ∑ k ∈ range (n + 1), om n k * p k = ∑ k ∈ range (K + 1), om n k * p k + ∑ k ∈ range (n + 1) \ range (K + 1), om n k * p k := by
    exact (sum_sdiff (range_mono (by omega))).symm.trans (add_comm _ _)
  have t1 : |∑ k ∈ range (K + 1), om n k * p k - ∑ k ∈ range (K + 1), om n k * PowerSeries.coeff k H| ≤ e := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => ?_).trans (hp K hK1))
    have hk' : (k : ℝ) ≤ δ * n := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)) hK1
    obtain ⟨o1, -⟩ := om_bound hq hn k (hk'.trans (by gcongr))
    rw [← mul_sub, abs_mul, abs_of_nonneg (om_nonneg n k), mul_comm]
    refine mul_le_mul_of_nonneg_left (o1.trans ?_) (abs_nonneg _)
    exact pow_le_pow_left₀ q0.le (by nlinarith) k
  have t2 : |∑ k ∈ range (n + 1) \ range (K + 1), om n k * p k| ≤ c3 / n ^ 3 := by
    have a1 : ∀ k ∈ range (n + 1) \ range (K + 1), |om n k * p k| ≤ Real.exp 1 * (n + 1) * Real.exp (a * √n) * Real.exp (-(b * n)) := by
      intro k hk
      simp only [mem_sdiff, mem_range, not_lt] at hk
      have h1 := ht k (by omega)
      have h2 : Real.exp (b * n) ≤ (q * q) ^ k := by
        rw [← Real.exp_log (show 0 < q * q by positivity), ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have := hK2 k (by omega)
        rw [hb, mul_right_comm]; exact mul_le_mul_of_nonneg_right this.le L0.le
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans h1
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum a1).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have a2 : ((#(range (n + 1) \ range (K + 1)) : ℕ) : ℝ) ≤ n := by
      rw [card_sdiff_of_subset (range_mono (by omega)), card_range, card_range]
      exact_mod_cast (by omega : n + 1 - (K + 1) ≤ n)
    have a3 : a * √n ≤ a ^ 2 / (2 * b) + b * n / 2 := by
      have s2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
      have : 0 ≤ (a - b * √n) ^ 2 / (2 * b) := by positivity
      have e : (a - b * √n) ^ 2 / (2 * b) = a ^ 2 / (2 * b) + b * n / 2 - a * √n := by
        rw [show b * (n : ℝ) / 2 = b * √n ^ 2 / 2 by rw [s2]]; field_simp; ring
      linarith
    have a4 : Real.exp (a * √n) * Real.exp (-(b * n)) ≤ Real.exp (a ^ 2 / (2 * b)) * Real.exp (-(b * n / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have a5 : (n : ℝ) ^ 5 * Real.exp (-(b * n / 2)) ≤ 120 * (2 / b) ^ 5 := by
      have := Real.pow_div_factorial_le_exp (b * n / 2) (by positivity) 5
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      calc _ = 120 * (2 / b) ^ 5 * ((b * n / 2) ^ 5 / (5 ! : ℝ)) := by
            rw [show (5 ! : ℝ) = 120 by norm_num [Nat.factorial]]; field_simp
        _ ≤ _ := by gcongr
    have a6 : (n : ℝ) + 1 ≤ 2 * n := by linarith
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ (n : ℝ) * (Real.exp 1 * (2 * n) * (Real.exp (a * √n) * Real.exp (-(b * n)))) * n ^ 3 := by
          rw [← mul_assoc (Real.exp 1 * (2 * (n : ℝ)))]; gcongr
      _ ≤ (n : ℝ) * (Real.exp 1 * (2 * n) * (Real.exp (a ^ 2 / (2 * b)) * Real.exp (-(b * n / 2)))) * n ^ 3 := by gcongr
      _ = 2 * Real.exp 1 * Real.exp (a ^ 2 / (2 * b)) * ((n : ℝ) ^ 5 * Real.exp (-(b * n / 2))) := by ring
      _ ≤ _ := by rw [hc3]; gcongr
  rw [e1] at dsum
  rw [e2]
  have b1 : c4 * h / n ^ 2 ≤ (c3 + c4) * h / n ^ 2 := by gcongr; linarith
  have b2 : c3 / n ^ 3 ≤ (c3 + c4) / (n : ℝ) ^ 3 := by gcongr; linarith
  rw [abs_le] at *
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, dsum.1, dsum.2]

end DiagonalExpansion
