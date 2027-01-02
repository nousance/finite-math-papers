module

public import Review.DiagonalSecondProof.Compare

@[expose] public section

/-! # The normalized permanents of two tables with the same margins -/

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

noncomputable section
namespace DiagonalSecond
open Finset DiagonalExpansion DiagonalLog
open scoped Classical Nat

variable {A : ℝ} {x : Ctx}

theorem pf_sum {n : ℕ} (hn : 1 ≤ n) (T : Matrix (Fin n) (Fin n) ℝ) : pf T = ∑ k ∈ range (n + 1), om n k * pk T k := by
  have := permanent (RingHom.id ℝ) hn T 1
  simpa [pf] using this

/-- The exponential tail. -/
theorem expo (a b : ℝ) (hb : 0 < b) : ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 1 ≤ n → (n + 1) * Real.exp (a * √n) * Real.exp (-(b * n)) ≤ c * (1 / (n : ℝ)) ^ 3 := by
  refine ⟨2 * Real.exp (a ^ 2 / (2 * b)) * (24 * (2 / b) ^ 4), by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : a * √n ≤ a ^ 2 / (2 * b) + b * n / 2 := by
    have h := Real.sq_sqrt hn0.le
    have h0 : 0 ≤ a ^ 2 - 2 * a * b * √n + b ^ 2 * n := by
      have := sq_nonneg (a - b * √n)
      have e : (a - b * √n) ^ 2 = a ^ 2 - 2 * a * b * √n + b ^ 2 * (√n) ^ 2 := by ring
      rw [e, h] at this; exact this
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    linarith
  have h2 : (b * n / 2) ^ 4 / 24 ≤ Real.exp (b * n / 2) := by
    have := Real.pow_div_factorial_le_exp (b * n / 2) (by positivity) 4
    simpa [Nat.factorial] using this
  have e1 : Real.exp (a * √n) * Real.exp (-(b * n)) ≤ Real.exp (a ^ 2 / (2 * b)) * Real.exp (-(b * n / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp (-(b * n / 2)) ≤ 24 * (2 / b) ^ 4 * (1 / (n : ℝ)) ^ 4 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc (1 : ℝ) = 24 * (2 / b) ^ 4 * (1 / (n : ℝ)) ^ 4 * ((b * n / 2) ^ 4 / 24) := by field_simp
      _ ≤ _ := by gcongr
  calc _ = (n + 1) * (Real.exp (a * √n) * Real.exp (-(b * n))) := by ring
    _ ≤ (2 * n) * (Real.exp (a ^ 2 / (2 * b)) * (24 * (2 / b) ^ 4 * (1 / (n : ℝ)) ^ 4)) := by
        refine mul_le_mul (by linarith) (e1.trans (mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le)) (by positivity) (by positivity)
    _ = _ := by field_simp

theorem coeff_mo_mul (f : PowerSeries ℝ) (a : ℝ) (r k : ℕ) : PowerSeries.coeff k (f * mo a r) = if r ≤ k then a * PowerSeries.coeff (k - r) f else 0 := by
  have : mo a r = a • (PowerSeries.X ^ r : PowerSeries ℝ) := by
    ext l; rw [coeff_mo, map_smul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
  rw [this, mul_smul_comm, map_smul, PowerSeries.coeff_mul_X_pow', smul_eq_mul]; split_ifs <;> simp

/-- The truncated value at 1. -/
def tv (x : Ctx) (f : PowerSeries ℝ) : ℝ := ∑ k ∈ range (x.K + 1), PowerSeries.coeff k f

theorem tv_shift (f : PowerSeries ℝ) (a : ℝ) (r : ℕ) (hr : r ≤ x.K) : |tv x (f * mo a r) - a * tv x f| ≤ |a| * ((r : ℝ) * (x.N f * (1 / 4) ^ (x.K + 1 - r))) := by
  have e : tv x (f * mo a r) = a * ∑ j ∈ range (x.K + 1 - r), PowerSeries.coeff j f := by
    rw [tv, ← sum_range_add_sum_Ico _ (show r ≤ x.K + 1 by omega), sum_eq_zero (s := range r) (fun k hk => by
      rw [coeff_mo_mul, if_neg (by have := mem_range.1 hk; omega)]), zero_add, sum_Ico_eq_sum_range, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_mo_mul, if_pos (by omega), show r + j - r = j by omega]
  have e2 : tv x f = ∑ j ∈ range (x.K + 1 - r), PowerSeries.coeff j f + ∑ j ∈ Ico (x.K + 1 - r) (x.K + 1), PowerSeries.coeff j f := by
    rw [tv, sum_range_add_sum_Ico _ (by omega)]
  rw [e, e2, show ∀ a b c : ℝ, a * b - a * (b + c) = -(a * c) by intros; ring, abs_neg, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have b : ∀ j ∈ Ico (x.K + 1 - r) (x.K + 1), |PowerSeries.coeff j f| ≤ x.N f * (1 / 4) ^ (x.K + 1 - r) := fun j hj => by
    have hj' := mem_Ico.1 hj
    have t : |PowerSeries.coeff j f| * 4 ^ j ≤ x.N f :=
      single_le_sum (f := fun k => |PowerSeries.coeff k f| * (4 : ℝ) ^ k) (fun k _ => by positivity) (mem_range.2 hj'.2)
    have t2 : |PowerSeries.coeff j f| ≤ x.N f * (1 / 4) ^ j := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact t
    exact t2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj'.1) (N0 x f))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum b).trans (le_of_eq ?_))
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show x.K + 1 - (x.K + 1 - r) = r by omega]

theorem om_sum : ∃ c : ℝ, 0 ≤ c ∧ ∀ (A : ℝ) (x : Ctx), Ok A x → ∀ f : PowerSeries ℝ,
    |∑ k ∈ range (x.K + 1), om x.n k * PowerSeries.coeff k f - tv x f| ≤ c * x.s ^ 2 * x.N f ∧
    |∑ k ∈ range (x.K + 1), om x.n k * PowerSeries.coeff k f| ≤ x.N f := by
  obtain ⟨c, c0, hc⟩ := poly_exp (q := 2) (by norm_num) 2
  refine ⟨c, c0.le, fun A x h f => ?_⟩
  have hs := h.s0; have hC := h.C1
  have hK : ∀ k ∈ range (x.K + 1), (k : ℝ) ≤ (1 - 1 / 2) * x.n := fun k hk => by
    have h1 : (k : ℝ) ≤ x.K := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hk)
    have h2 := h.deg
    have h3 : (1 : ℝ) ≤ CC A ^ 3 := one_le_pow₀ hC
    have : 0 ≤ (x.K : ℝ) := by positivity
    nlinarith
  constructor
  · rw [tv, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [Ctx.N, nrm, mul_sum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨-, h2, h3, -, -⟩ := om_bound (q := 2) (by norm_num) h.good.n1 k (hK k hk)
    rw [← sub_one_mul, abs_mul, abs_of_nonneg h2]
    have : om x.n k - 1 ≤ c * x.s ^ 2 * 4 ^ k := by
      refine h3.trans ?_
      rw [div_eq_mul_one_div, h.inv, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
      have := hc k
      calc _ = 2 ^ k * (k : ℝ) ^ 2 * x.s ^ 2 := by ring
        _ ≤ 2 ^ k * (c * 2 ^ k) * x.s ^ 2 := by gcongr
        _ = _ := by ring
    calc _ ≤ c * x.s ^ 2 * 4 ^ k * |PowerSeries.coeff k f| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = _ := by ring
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [Ctx.N, nrm]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨h1, -, -, -, -⟩ := om_bound (q := 2) (by norm_num) h.good.n1 k (hK k hk)
    rw [abs_mul, abs_of_nonneg (om_nonneg _ _), mul_comm]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg _)
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

/-- The choice of the degree. -/
def Kn (A : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) / (512 * CC A ^ 3)⌋₊

/-- The relative change. -/
def e1 (x y : Ctx) : ℝ := (tS x 4 - tS y 4) / 8 + ((tS x 6 - tS y 6) / 12 - (K3 x - K3 y) / 3)

theorem quarter (A : ℝ) (hC : 1 ≤ CC A) (n : ℕ) : (1 / 4 : ℝ) ^ (Kn A n + 1) ≤ Real.exp (-(Real.log 4 / (512 * CC A ^ 3) * n)) := by
  have h1 : (n : ℝ) / (512 * CC A ^ 3) < Kn A n + 1 := Nat.lt_floor_add_one _
  have l4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div], ← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  have := mul_le_mul_of_nonneg_left h1.le l4.le
  calc _ = -(Real.log 4 * (Kn A n + 1)) := by ring
    _ ≤ -(Real.log 4 * (n / (512 * CC A ^ 3))) := by linarith
    _ = _ := by ring

/-- The terms of degree more than K. -/
theorem tailsum (A : ℝ) (hC : 1 ≤ CC A) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, Ok A x → x.K = Kn A x.n →
    |pf x.T - ∑ k ∈ range (x.K + 1), om x.n k * PowerSeries.coeff k x.F| ≤ c * x.s ^ 5 ∧ (1 / 4 : ℝ) ^ (x.K + 1) ≤ c * x.s ^ 5 := by
  have l4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨c, c0, hc⟩ := expo (8 * A) (Real.log 4 / (512 * CC A ^ 3)) (by positivity)
  refine ⟨2 * Real.exp 1 * c + c, by positivity, fun x h hK => ?_⟩
  have hs := h.s0; have hA := h.A1
  have t := hc x.n h.good.n1
  rw [h.inv, ← pow_mul] at t
  have q := quarter A hC x.n
  rw [← hK] at q
  have s65 : c * x.s ^ (2 * 3) ≤ c * x.s ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le h.s1 (by norm_num)) c0
  have hn := h.n0
  have q2 : (x.n + 1) * Real.exp (8 * A * √x.n) * (1 / 4) ^ (x.K + 1) ≤ c * x.s ^ 5 :=
    (mul_le_mul_of_nonneg_left q (by positivity)).trans (t.trans s65)
  have c5 : 0 ≤ c * x.s ^ 5 := by positivity
  have e5 : 0 ≤ Real.exp 1 * (c * x.s ^ 5) := by positivity
  constructor
  · have hKn : x.K ≤ x.n := by
      have h1 := h.deg
      have h3 : (1 : ℝ) ≤ CC A ^ 3 := one_le_pow₀ hC
      have : (x.K : ℝ) ≤ x.n := by have : 0 ≤ (x.K : ℝ) := by positivity
                                   nlinarith
      exact_mod_cast this
    rw [pf_sum h.good.n1, ← sum_range_add_sum_Ico _ (show x.K + 1 ≤ x.n + 1 by omega)]
    rw [show ∑ k ∈ range (x.K + 1), om x.n k * PowerSeries.coeff k x.F = ∑ k ∈ range (x.K + 1), om x.n k * pk x.T k from rfl, add_sub_cancel_left]
    have sm := h.small
    have b : ∀ k ∈ Ico (x.K + 1) (x.n + 1), |om x.n k * pk x.T k| ≤ Real.exp 1 * ((x.n + 1) * Real.exp (8 * A * √x.n)) * (1 / 4) ^ k := fun k hk => by
      have t := DiagonalExpansion.tail h.good (θ := 4) (by norm_num) (by linarith) (Nat.lt_succ_iff.1 (mem_Ico.1 hk).2)
      have e : Real.exp (4 * (A * √x.m) / (1 - 4 * (A * x.s))) ≤ Real.exp (8 * A * √x.n) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_iff₀ (by linarith)]
        have : √(x.m : ℝ) ≤ √x.n := Real.sqrt_le_sqrt (by exact_mod_cast h.good.mn)
        have h0 : 0 ≤ √(x.n : ℝ) := by positivity
        have h2 : (1 : ℝ) / 2 ≤ 1 - 4 * (A * x.s) := by linarith
        calc _ ≤ 4 * (A * √x.n) := by gcongr
          _ = 8 * A * √x.n * (1 / 2) := by ring
          _ ≤ _ := by gcongr
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      refine t.trans ?_
      calc _ ≤ Real.exp 1 * (x.n + 1) * Real.exp (8 * A * √x.n) := by gcongr
        _ = _ := by ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum b).trans ?_)
    rw [← mul_sum, sum_Ico_eq_sum_range]
    have g : ∑ j ∈ range (x.n + 1 - (x.K + 1)), (1 / 4 : ℝ) ^ (x.K + 1 + j) ≤ (1 / 4) ^ (x.K + 1) * 2 := by
      simp only [pow_add _ (x.K + 1), ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := geom_sum_eq (show (1 / 4 : ℝ) ≠ 1 by norm_num) (x.n + 1 - (x.K + 1))
      rw [this]
      have : 0 < (1 / 4 : ℝ) ^ (x.n + 1 - (x.K + 1)) := by positivity
      rw [div_le_iff_of_neg (by norm_num)]; linarith
    calc _ ≤ Real.exp 1 * ((x.n + 1) * Real.exp (8 * A * √x.n)) * ((1 / 4) ^ (x.K + 1) * 2) := by gcongr
      _ = 2 * Real.exp 1 * ((x.n + 1) * Real.exp (8 * A * √x.n) * (1 / 4) ^ (x.K + 1)) := by ring
      _ ≤ 2 * Real.exp 1 * (c * x.s ^ 5) := by gcongr
      _ ≤ _ := by linarith
  · have : (1 : ℝ) ≤ (x.n + 1) * Real.exp (8 * A * √x.n) := by
      have : 1 ≤ Real.exp (8 * A * √x.n) := Real.one_le_exp (by positivity)
      nlinarith
    have q3 : (1 / 4 : ℝ) ^ (x.K + 1) ≤ (x.n + 1) * Real.exp (8 * A * √x.n) * (1 / 4) ^ (x.K + 1) := le_mul_of_one_le_left (by positivity) this
    linarith

end DiagonalSecond
