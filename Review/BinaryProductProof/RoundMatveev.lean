module

public import Review.BinaryProductProof.RoundSeven
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! # Sides beyond `10^20` from Matveev's bound

The bound is a hypothesis. It gives a separation `exp (-m/128)` of the two leading terms, and
the error terms are smaller. -/

namespace SignProjection.Round

open Spanning Spanning.Tables

/-- Matveev's bound for three positive numbers with exponents `1, m, g`, where `g ≤ m`, in the
form of Bugeaud, Mignotte and Siksek, Theorem 9.4, real case, degree one. `H` is the product of
the modified heights. -/
def Matveev (a₁ a₂ a₃ H : ℝ) : Prop :=
  ∀ m g : ℕ, 10^20 ≤ m → g ≤ m → a₁ * a₂^m * a₃^g ≠ 1 →
    -(1.4 * 30^6 * (3 : ℝ)^(4.5 : ℝ) * H * (1 + Real.log m)) < Real.log |a₁ * a₂^m * a₃^g - 1|

theorem log_le_nat {x : ℝ} {n : ℕ} (hx : 0 < x) (h : x ≤ (27/10)^n) : Real.log x ≤ n := by
  rw [Real.log_le_iff_le_exp hx]
  have e : Real.exp (n : ℝ) = Real.exp 1 ^ n := by rw [← Real.exp_natCast_mul, mul_one]
  rw [e]
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n)

theorem heights : Real.log 10 ≤ 3 ∧ Real.log 85 ≤ 5 ∧ Real.log 24 ≤ 4 ∧
    Real.log 5 ≤ 2 ∧ Real.log 33 ≤ 4 ∧ Real.log 16 ≤ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast log_le_nat (x := 10) (n := 3) (by norm_num) (by norm_num)
  · exact_mod_cast log_le_nat (x := 85) (n := 5) (by norm_num) (by norm_num)
  · exact_mod_cast log_le_nat (x := 24) (n := 4) (by norm_num) (by norm_num)
  · exact_mod_cast log_le_nat (x := 5) (n := 2) (by norm_num) (by norm_num)
  · exact_mod_cast log_le_nat (x := 33) (n := 4) (by norm_num) (by norm_num)
  · exact_mod_cast log_le_nat (x := 16) (n := 3) (by norm_num) (by norm_num)

theorem rpow_bound : (3 : ℝ)^(4.5 : ℝ) ≤ 141 := by
  have h : ((3 : ℝ)^(4.5 : ℝ))^2 = 19683 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (4.5 : ℝ) * ((2 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have pos : (0 : ℝ) ≤ (3 : ℝ)^(4.5 : ℝ) := by positivity
  nlinarith

theorem log_bound {m : ℕ} (hm : 10^20 ≤ m) : 1 + Real.log m ≤ 51 + m/10^17 := by
  have hm' : (10 : ℝ)^20 ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hm'
  have e : Real.log m = Real.log (10^17) + Real.log (m/10^17) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have a : Real.log ((10 : ℝ)^17) ≤ 51 := by
    rw [Real.log_pow]
    have := heights.1
    push_cast
    linarith
  have b := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ)/10^17 by positivity)
  calc 1 + Real.log m = 1 + (Real.log (10^17) + Real.log (m/10^17)) := by rw [e]
    _ ≤ 1 + (51 + ((m : ℝ)/10^17 - 1)) := add_le_add_right (add_le_add a b) 1
    _ = 51 + m/10^17 := by ring

/-- The bound in the form used: the product is not within `exp (-m/128)` of one. -/
theorem matveev_exp {a₁ a₂ a₃ H : ℝ} (hH : 0 ≤ H) (hH' : H ≤ 60) (hM : Matveev a₁ a₂ a₃ H)
    {m g : ℕ} (hm : 10^20 ≤ m) (hg : g ≤ m) (ne : a₁ * a₂^m * a₃^g ≠ 1) :
    Real.exp (-(m/128)) < |a₁ * a₂^m * a₃^g - 1| := by
  have h := hM m g hm hg ne
  have hm' : (10 : ℝ)^20 ≤ m := by exact_mod_cast hm
  have l0 : 0 ≤ 1 + Real.log m := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ m by linarith)
    linarith
  have r0 : (0 : ℝ) ≤ (3 : ℝ)^(4.5 : ℝ) := by positivity
  have s1 : 1.4 * 30^6 * (3 : ℝ)^(4.5 : ℝ) * H ≤ 1.4 * 30^6 * 141 * 60 :=
    mul_le_mul (mul_le_mul_of_nonneg_left rpow_bound (by norm_num)) hH' hH (by norm_num)
  have h20 : (100000000000000000000 : ℝ) ≤ m := le_trans (by norm_num) hm'
  have K : 1.4 * 30^6 * (3 : ℝ)^(4.5 : ℝ) * H * (1 + Real.log m) ≤ (m : ℝ)/128 := by
    calc 1.4 * 30^6 * (3 : ℝ)^(4.5 : ℝ) * H * (1 + Real.log m)
        ≤ 1.4 * 30^6 * 141 * 60 * (51 + m/10^17) :=
          mul_le_mul s1 (log_bound hm) l0 (by norm_num)
      _ ≤ (m : ℝ)/128 := by norm_num; linarith
  rw [← Real.lt_log_iff_exp_lt (abs_pos.mpr (sub_ne_zero.mpr ne))]
  linarith

/-! ## The leading terms are never equal -/

theorem ne6 {m : ℕ} (hm : 1 ≤ m) (g : ℕ) : P6 m g ≠ Q6 m g := by
  intro h
  have e : 20 * 168^m * 24^g = 6 * 170^m * 17^g := by
    have : ((20 * 168^m * 24^g : ℕ) : ℝ) = ((6 * 170^m * 17^g : ℕ) : ℝ) := by
      push_cast; exact h
    exact Nat.cast_injective this
  have p : Nat.Prime 7 := by norm_num
  have d : 7 ∣ 6 * 170^m * 17^g := by
    rw [← e]
    exact ((dvd_pow (show 7 ∣ 168 by norm_num) (by omega)).mul_left 20).mul_right _
  rcases p.dvd_mul.mp d with d | d
  · rcases p.dvd_mul.mp d with d | d
    · exact absurd d (by norm_num)
    · exact absurd (p.dvd_of_dvd_pow d) (by norm_num)
  · exact absurd (p.dvd_of_dvd_pow d) (by norm_num)

theorem ne7 {m : ℕ} (hm : 1 ≤ m) (g : ℕ) : P7 m g ≠ Q7 m g := by
  intro h
  have e : 315 * 384^m * 48^g = 63 * 396^m * 33^g := by
    have : ((315 * 384^m * 48^g : ℕ) : ℝ) = ((63 * 396^m * 33^g : ℕ) : ℝ) := by
      push_cast; exact h
    exact Nat.cast_injective this
  have p : Nat.Prime 11 := by norm_num
  have d : 11 ∣ 315 * 384^m * 48^g := by
    rw [e]
    exact ((dvd_pow (show 11 ∣ 396 by norm_num) (by omega)).mul_left 63).mul_right _
  rcases p.dvd_mul.mp d with d | d
  · rcases p.dvd_mul.mp d with d | d
    · exact absurd d (by norm_num)
    · exact absurd (p.dvd_of_dvd_pow d) (by norm_num)
  · exact absurd (p.dvd_of_dvd_pow d) (by norm_num)

theorem sep6_tail (hM : Matveev (10/3) (84/85) (24/17) (3*5*4)) {m g : ℕ} (hm : 10^20 ≤ m)
    (hg : g ≤ m) : Sep (P6 m g) (Q6 m g) (Real.exp (-(m/128))) := by
  refine sep_of_abs (P6_pos m g) (Q6_pos m g) (Real.exp_pos _).le ?_
  rw [ratio6]
  refine matveev_exp (by norm_num) (by norm_num) hM hm hg ?_
  rw [← ratio6]
  intro h
  exact ne6 (le_trans (by norm_num) hm) g ((div_eq_one_iff_eq (Q6_pos m g).ne').mp h)

theorem sep7_tail (hM : Matveev 5 (32/33) (16/11) (2*4*3)) {m g : ℕ} (hm : 10^20 ≤ m)
    (hg : g ≤ m) : Sep (P7 m g) (Q7 m g) (Real.exp (-(m/128))) := by
  refine sep_of_abs (P7_pos m g) (Q7_pos m g) (Real.exp_pos _).le ?_
  rw [ratio7]
  refine matveev_exp (by norm_num) (by norm_num) hM hm hg ?_
  rw [← ratio7]
  intro h
  exact ne7 (le_trans (by norm_num) hm) g ((div_eq_one_iff_eq (Q7_pos m g).ne').mp h)

/-! ## The error terms are smaller -/

theorem exp_small {c x y : ℝ} (h : c ≤ 1 + (y - x)) : c * Real.exp (-y) ≤ Real.exp (-x) := by
  calc c * Real.exp (-y) ≤ Real.exp (y - x) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (y - x)]) (Real.exp_pos _).le
    _ = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring

theorem pow_le_exp {q c : ℝ} (hq : 0 ≤ q) (h : q ≤ Real.exp (-c)) (n : ℕ) :
    q^n ≤ Real.exp (-(n * c)) := by
  calc q^n ≤ Real.exp (-c)^n := pow_le_pow_left₀ hq h n
    _ = Real.exp (-(n * c)) := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- `1/q ≤ exp (-1/n)` when `e ≤ q^n`. -/
theorem inv_le_exp {n : ℕ} (hn : n ≠ 0) {q : ℝ} (hq : 0 < q) (h : 2.7182818286 ≤ q^n) :
    q⁻¹ ≤ Real.exp (-(1/n)) := by
  have le : Real.exp (1/n) ≤ q := by
    by_contra no
    have := pow_lt_pow_left₀ (not_le.mp no) hq.le hn
    rw [← Real.exp_natCast_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn)] at this
    linarith [Real.exp_one_lt_d9]
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) le

theorem small6_tail {m g : ℕ} (hm : 10^20 ≤ m) (hg : m < 32 * (g+1) + 110) :
    2 * (10^10 * (27/28 : ℝ)^m) + (10/17)^g < Real.exp (-(m/128)) := by
  have hm' : (10 : ℝ)^20 ≤ m := by exact_mod_cast hm
  have hg' : (m : ℝ) < 32 * (g+1) + 110 := by exact_mod_cast hg
  have a := pow_le_exp (q := 27/28) (c := 1/28) (by norm_num)
    (by linarith [Real.add_one_le_exp (-(1/28 : ℝ))]) m
  have half : (10/17 : ℝ) ≤ Real.exp (-(1/2)) := by
    have := inv_le_exp (n := 2) (by norm_num) (q := 17/10) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  have b := pow_le_exp (q := 10/17) (c := 1/2) (by norm_num) half g
  have a' := exp_small (c := 8 * 10^10) (x := m/128) (y := m * (1/28)) (by linarith)
  have b' := exp_small (c := 4) (x := m/128) (y := g * (1/2)) (by linarith)
  have pos := Real.exp_pos (-(m/128 : ℝ))
  linarith

theorem small7_tail {m g : ℕ} (hm : 10^20 ≤ m) (hg : m < 13 * (g+1) + 60) :
    2/5 * (2/3 : ℝ)^g < Real.exp (-(m/128)) := by
  have hm' : (10 : ℝ)^20 ≤ m := by exact_mod_cast hm
  have hg' : (m : ℝ) < 13 * (g+1) + 60 := by exact_mod_cast hg
  have third : (2/3 : ℝ) ≤ Real.exp (-(1/3)) := by
    have := inv_le_exp (n := 3) (by norm_num) (q := 3/2) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  have b := pow_le_exp (q := 2/3) (c := 1/3) (by norm_num) third g
  have b' := exp_small (c := 1) (x := m/128) (y := g * (1/3)) (by linarith)
  have pos := Real.exp_pos (-(m/128 : ℝ))
  linarith

end SignProjection.Round
