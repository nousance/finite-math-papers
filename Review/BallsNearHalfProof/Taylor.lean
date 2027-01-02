module

public import Review.BallsDegrees.Solution
public import Review.BallsCrossing.Solution
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # The largest ball near half density -/

noncomputable section
namespace BallsNear
open Real

/-- (1 + x) log (1 + x) + (1 - x) log (1 - x) = x² + O(x⁴). -/
lemma entropy {x : ℝ} (h : |x| ≤ 1 / 2) : |(1 + x) * log (1 + x) + (1 - x) * log (1 - x) - x ^ 2| ≤ 9 * x ^ 4 := by
  have b1 := abs_log_sub_add_sum_range_le (x := x) (by linarith) 3
  have b2 := abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 3
  rw [abs_neg] at b2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add] at b1 b2
  have x4 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have fr : |x| ^ (3 + 1) / (1 - |x|) ≤ 2 * x ^ 4 := by
    rw [show 3 + 1 = 4 from rfl, x4, div_le_iff₀ (by linarith)]
    have : 0 ≤ x ^ 4 := by positivity
    nlinarith
  have b1 := abs_le.mp (b1.trans fr); have b2 := abs_le.mp (b2.trans fr)
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have p4 : 0 ≤ x ^ 4 := by positivity
  norm_num at b1 b2
  set u := log (1 + x); set v := log (1 - x)
  have e1 : |u - (x - x ^ 2 / 2 + x ^ 3 / 3)| ≤ 2 * x ^ 4 := by rw [abs_le]; constructor <;> nlinarith [b2.1, b2.2]
  have e2 : |v - (-x - x ^ 2 / 2 - x ^ 3 / 3)| ≤ 2 * x ^ 4 := by rw [abs_le]; constructor <;> nlinarith [b1.1, b1.2]
  have id : (1 + x) * u + (1 - x) * v - x ^ 2 = (1 + x) * (u - (x - x ^ 2 / 2 + x ^ 3 / 3)) +
      (1 - x) * (v - (-x - x ^ 2 / 2 - x ^ 3 / 3)) + 2 / 3 * x ^ 4 := by ring
  rw [id]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + x), abs_of_nonneg (by linarith : 0 ≤ 1 - x),
    abs_of_nonneg (by positivity : 0 ≤ 2 / 3 * x ^ 4)]
  have := mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ 1 + x)
  have := mul_le_mul_of_nonneg_left e2 (by linarith : 0 ≤ 1 - x)
  linarith

/-- F with sum S and difference δ of its arguments. -/
lemma F_split {S δ : ℝ} (hS : 0 < S) (h : |δ| < S) : 2 * FiniteMath.Verification.BallsDegrees.F ((S + δ) / 2) ((S - δ) / 2) =
    2 * S * log 2 - S * ((1 + δ / S) * log (1 + δ / S) + (1 - δ / S) * log (1 - δ / S)) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have p1 : 0 < 1 + δ / S := by have : -1 < δ / S := by rw [lt_div_iff₀ hS]; linarith
                                linarith
  have p2 : 0 < 1 - δ / S := by have : δ / S < 1 := by rw [div_lt_iff₀ hS]; linarith
                                linarith
  have e1 : (S + δ) / 2 = S / 2 * (1 + δ / S) := by field_simp
  have e2 : (S - δ) / 2 = S / 2 * (1 - δ / S) := by field_simp
  have e3 : (S + δ) / 2 + (S - δ) / 2 = S := by ring
  unfold FiniteMath.Verification.BallsDegrees.F
  rw [e3, e1, e2, log_mul (by positivity) p1.ne', log_mul (by positivity) p2.ne', log_div hS.ne' (by norm_num)]
  ring

/-- The second candidate near half density. -/
lemma second {n d : ℝ} (hz : 1 ≤ n - 2 * d) (hn : 10 * (n - 2 * d) ≤ n) :
    |2 * FiniteMath.Verification.BallsDegrees.F d (n - d - √(d * (n - 2 * d))) - ((2 * n - √(2 * n * (n - 2 * d))) * log 2 - (n - 2 * d) / 2)| ≤
      60 * ((n - 2 * d) * √(n - 2 * d) / √n) := by
  set z := n - 2 * d with hzd
  have n0 : 0 < n := by linarith
  have z0 : 0 < z := by linarith
  have dv : d = (n - z) / 2 := by rw [hzd]; ring
  have d0 : 0 < d := by rw [dv]; linarith
  set a := √z; set b := √n
  have a2 : a * a = z := mul_self_sqrt z0.le
  have b2 : b * b = n := mul_self_sqrt n0.le
  have a0 : 0 < a := sqrt_pos.mpr z0
  have b0 : 0 < b := sqrt_pos.mpr n0
  have ab : 3 * a ≤ b := by nlinarith
  set s := √(d * z); set P := √(2 * n * z)
  have s2 : s * s = d * z := mul_self_sqrt (by positivity)
  have P2 : P * P = 2 * n * z := mul_self_sqrt (by positivity)
  have s0 : 0 < s := sqrt_pos.mpr (by positivity)
  have P0 : 0 < P := sqrt_pos.mpr (by positivity)
  have err : z * a / b = a ^ 3 / b := by rw [← a2]; ring
  rw [err]
  have ez : z = a ^ 2 := by rw [sq, a2]
  have en : n = b ^ 2 := by rw [sq, b2]
  have sab : s ≤ a * b := by
    by_contra c; push Not at c
    have : a * b * (a * b) < s * s := mul_self_lt_mul_self (by positivity) c
    rw [s2] at this; nlinarith
  have zs : z ≤ s := by
    by_contra c; push Not at c
    have : s * s < z * z := mul_self_lt_mul_self s0.le c
    rw [s2] at this; nlinarith
  have s4 : 4 * s ≤ n := by
    by_contra c; push Not at c
    have : n * n < (4 * s) * (4 * s) := mul_self_lt_mul_self n0.le c
    nlinarith
  -- the square roots
  have r1 : 2 * s ≤ P := by
    by_contra c; push Not at c
    have := mul_self_lt_mul_self P0.le c
    nlinarith
  have r2 : P - 2 * s ≤ 2 * (a ^ 3 / b) := by
    have pab : a * b ≤ P := by
      by_contra c; push Not at c
      have := mul_self_lt_mul_self P0.le c
      nlinarith
    have e : (P - 2 * s) * (P + 2 * s) = 2 * a ^ 4 := by
      have : (P - 2 * s) * (P + 2 * s) = P * P - 4 * (s * s) := by ring
      rw [this, P2, s2, dv, ez]; ring
    have : (P - 2 * s) * (a * b) ≤ 2 * a ^ 4 := by
      rw [← e]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [← mul_div_assoc, le_div_iff₀ b0]
    have h : (P - 2 * s) * b * a ≤ 2 * a ^ 3 * a := by nlinarith
    exact le_of_mul_le_mul_right h a0
  set S := n - s with hSd
  set δ := s - z with hδ
  have S0 : 3 / 4 * n ≤ S := by rw [hSd]; linarith
  have Sp : 0 < S := by linarith
  have δ0 : 0 ≤ δ := by rw [hδ]; linarith
  have δs : δ ≤ s := by rw [hδ]; linarith
  have args : d = (S + δ) / 2 ∧ n - d - s = (S - δ) / 2 := by
    constructor
    · rw [hSd, hδ, dv]; ring
    · rw [hSd, hδ, dv]; ring
  have x0 : 0 ≤ δ / S := by positivity
  have x1 : δ / S ≤ 1 / 2 := by rw [div_le_iff₀ Sp]; linarith
  have main := entropy (x := δ / S) (by rw [abs_of_nonneg x0]; exact x1)
  set ψ := (1 + δ / S) * log (1 + δ / S) + (1 - δ / S) * log (1 - δ / S)
  have t1 : |S * ψ - δ ^ 2 / S| ≤ 40 * (a ^ 3 / b) := by
    have e : S * ψ - δ ^ 2 / S = S * (ψ - (δ / S) ^ 2) := by field_simp
    rw [e, abs_mul, abs_of_pos Sp]
    have e2 : S * (9 * (δ / S) ^ 4) = 9 * δ ^ 4 / S ^ 3 := by field_simp
    refine (mul_le_mul_of_nonneg_left main Sp.le).trans ?_
    rw [e2]
    have h1 : δ ^ 4 ≤ (a * b) ^ 4 := pow_le_pow_left₀ δ0 (δs.trans sab) 4
    have h2 : (3 / 4 * n) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by positivity) S0 3
    calc 9 * δ ^ 4 / S ^ 3 ≤ 9 * (a * b) ^ 4 / (3 / 4 * n) ^ 3 := by gcongr
      _ = 64 / 3 * (a / b) * (a ^ 3 / b) := by rw [en]; field_simp; norm_num
      _ ≤ 64 / 3 * 1 * (a ^ 3 / b) := by
          have : a / b ≤ 1 := by rw [div_le_one b0]; linarith
          gcongr
      _ ≤ _ := by have : 0 ≤ a ^ 3 / b := by positivity
                  linarith
  have t2 : |δ ^ 2 / S - z / 2| ≤ 4 * (a ^ 3 / b) := by
    have e : δ ^ 2 / S - z / 2 = (z ^ 2 - 3 * z * s) / (2 * S) := by
      rw [div_sub_div _ _ Sp.ne' two_ne_zero, mul_comm S 2]; congr 1
      have : δ ^ 2 = d * z - 2 * z * s + z ^ 2 := by rw [hδ]; linear_combination s2
      rw [this, hSd, dv]; ring
    rw [e, abs_div, abs_of_pos (by linarith : 0 < 2 * S), div_le_iff₀ (by linarith)]
    have h1 : |z ^ 2 - 3 * z * s| ≤ 3 * z * (a * b) := by
      rw [abs_le]; constructor <;> nlinarith
    refine h1.trans ?_
    calc 3 * z * (a * b) = 4 * (a ^ 3 / b) * (2 * (3 / 8 * n)) := by rw [en, ez]; field_simp; norm_num
      _ ≤ _ := by gcongr; linarith
  rw [args.1]
  have k : n - (S + δ) / 2 - s = (S - δ) / 2 := by rw [← args.1]; exact args.2
  rw [k, F_split Sp (by rw [abs_of_nonneg δ0]; linarith)]
  have l0 : 0 < log 2 := log_pos (by norm_num)
  have l1 : log 2 ≤ 1 := by have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have e : 2 * S * log 2 - S * ψ - ((2 * n - P) * log 2 - z / 2) = (P - 2 * s) * log 2 - (S * ψ - δ ^ 2 / S) - (δ ^ 2 / S - z / 2) := by
    rw [hSd]; ring
  rw [e]
  have t3 : (P - 2 * s) * log 2 ≤ 2 * (a ^ 3 / b) := (mul_le_of_le_one_right (by linarith) l1).trans r2
  have t4 : 0 ≤ (P - 2 * s) * log 2 := mul_nonneg (by linarith) l0.le
  have q : 0 ≤ a ^ 3 / b := by positivity
  rw [abs_le] at t1 t2 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]

open FiniteMath.Verification.BallsDegrees (M G)

theorem near_half : ∃ C : ℝ, ∀ n d : ℕ, 1 ≤ (n : ℝ) - 2 * d → 10 * ((n : ℝ) - 2 * d) ≤ n →
    |log ((M n d : ℝ) - 1) - ((2 * n - √(2 * n * (n - 2 * d))) * log 2 - (n - 2 * d) / 2 - log n)| ≤
      C * (1 + (n - 2 * d) * √(n - 2 * d) / √n) := by
  obtain ⟨-, c, C, c0, C0, h⟩ := FiniteMath.Verification.BallsDegrees.degrees
  obtain ⟨p, p1, p2, p3, p4, -⟩ := FiniteMath.Verification.BallsCrossing.crossing
  refine ⟨|log c| + |log C| + 3 + 60, fun n d hz hn => ?_⟩
  have n0 : (0 : ℝ) < n := by linarith
  have d1 : (9 / 20 : ℝ) * n ≤ d := by linarith
  have d2 : (d : ℝ) < n / 2 := by linarith
  have d0 : (0 : ℝ) < d := by nlinarith
  have hd : 0 < d := by exact_mod_cast d0
  have hdn : 2 * d ≤ n := by have : (2 : ℝ) * d ≤ n := by linarith
                             exact_mod_cast this
  obtain ⟨lo, up⟩ := h n d hd hdn
  have sep := (p4 n d (by linarith) d2).2 (by rw [lt_div_iff₀ n0]; have := abs_lt.mp p3; nlinarith)
  have eG : G n d = 2 * FiniteMath.Verification.BallsDegrees.F d (n - d - √(d * (n - 2 * d))) := by
    have cc : ¬ (3 * d ≤ n ∨ n = 2 * d) := by
      rintro (c | c)
      · have : (3 * d : ℝ) ≤ n := by exact_mod_cast c
        linarith
      · have : (n : ℝ) = 2 * d := by exact_mod_cast c
        linarith
    unfold G; rw [if_neg cc]; exact max_eq_right sep.le
  have K0 : (0 : ℝ) < (n : ℝ) ^ 2 / d ^ 3 * exp (G n d) := by positivity
  have pos : 0 < (M n d : ℝ) - 1 := lt_of_lt_of_le (by positivity) lo
  have l1 := log_le_log (by positivity) lo
  have l2 := log_le_log pos up
  have lK : log ((n : ℝ) ^ 2 / d ^ 3 * exp (G n d)) = -log n - 3 * log (d / n) + G n d := by
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp, log_div (by positivity) (by positivity), log_pow, log_pow,
      log_div d0.ne' n0.ne']; push_cast; ring
  rw [log_mul c0.ne' K0.ne', lK] at l1
  rw [log_mul C0.ne' K0.ne', lK] at l2
  have q1 : log (d / n) ≤ 0 := log_nonpos (by positivity) (by rw [div_le_one n0]; linarith)
  have q2 : -1 ≤ log (d / n) := by
    rw [le_log_iff_exp_le (by positivity), le_div_iff₀ n0]
    have : exp (-1) ≤ 9 / 20 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := exp_one_gt_d9; linarith
    nlinarith
  have t := second hz hn
  rw [← eG] at t
  set e := ((n : ℝ) - 2 * d) * √(n - 2 * d) / √n
  have e0 : 0 ≤ e := by have : (0 : ℝ) ≤ n - 2 * d := by linarith
                        positivity
  have a1 := neg_abs_le (log c); have a2 := le_abs_self (log C)
  have a3 := abs_nonneg (log c); have a4 := abs_nonneg (log C)
  rw [abs_le] at t ⊢
  have big : (|log c| + |log C| + 3 + 60) * (1 + e) = (|log c| + |log C| + 3) * e + (|log c| + |log C| + 3) + 60 + 60 * e := by ring
  have big2 : 0 ≤ (|log c| + |log C| + 3) * e := by positivity
  rw [big]
  constructor <;> linarith [t.1, t.2]

/-- The nearest odd order. -/
theorem odd_order : ∃ C : ℝ, ∀ n d : ℕ, n = 2 * d + 1 → 10 ≤ n →
    |logb 2 ((M n d : ℝ) - 1) - (2 * n - √(2 * n) - logb 2 n)| ≤ C := by
  obtain ⟨C, h⟩ := near_half
  refine ⟨(|C| * 2 + 1) / log 2, fun n d e hn => ?_⟩
  have z : (n : ℝ) - 2 * d = 1 := by rw [e]; push_cast; ring
  have n1 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have h := h n d z.ge (by rw [z]; linarith)
  rw [z, sqrt_one, mul_one, mul_one] at h
  have l0 : 0 < log 2 := log_pos (by norm_num)
  have s1 : 1 / √(n : ℝ) ≤ 1 := by
    rw [div_le_one (sqrt_pos.mpr (by linarith)), one_le_sqrt]; linarith
  have s0 : 0 ≤ 1 / √(n : ℝ) := by positivity
  have h2 : C * (1 + 1 / √(n : ℝ)) ≤ |C| * 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  have h := abs_le.mp (h.trans h2)
  have id : logb 2 ((M n d : ℝ) - 1) - (2 * n - √(2 * n) - logb 2 n) =
      (log ((M n d : ℝ) - 1) - ((2 * n - √(2 * n)) * log 2 - log n)) / log 2 := by
    unfold logb; field_simp
  rw [id, abs_div, abs_of_pos l0]
  refine div_le_div_of_nonneg_right ?_ l0.le
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

end BallsNear
