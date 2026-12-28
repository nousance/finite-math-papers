module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Comparisons of powers and logarithms
-/

noncomputable section
namespace LostFit

/-- The threshold for the discrepancy. -/
def threshold (N : ℕ) : ℝ := 2 * Real.log (2*N) / √N

theorem log_power {N : ℕ} (hN : 1 ≤ N) {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1) :
    Real.log (2*N) ≤ 2 * (N:ℝ)^e / e := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  refine (Real.log_le_rpow_div (by positivity) e0).trans (div_le_div_of_nonneg_right ?_ e0.le)
  rw [Real.mul_rpow (by norm_num) N0.le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg N0.le _)
  calc (2:ℝ)^e ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) e1
    _ = 2 := by norm_num

theorem log_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 < Real.log (2*N) := by
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  exact Real.log_pos (by linarith)

theorem threshold_pos {N : ℕ} (hN : 1 ≤ N) : 0 < threshold N := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have := log_nonneg hN
  unfold threshold
  positivity

theorem root_power {N : ℕ} : 1/√(N:ℝ) = (N:ℝ)^(-(1/2:ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _), one_div]

theorem threshold_le {N : ℕ} (hN : 1 ≤ N) {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1) :
    threshold N ≤ 4/e * (N:ℝ)^(e-1/2) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have h := log_power hN e0 e1
  have p : (N:ℝ)^(e-1/2) = (N:ℝ)^e * (1/√N) := by
    rw [root_power, ← Real.rpow_add N0]; congr 1
  rw [p, threshold]
  calc _ = 2 * Real.log (2*N) * (1/√N) := by ring
    _ ≤ 2 * (2 * (N:ℝ)^e / e) * (1/√N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem power_le {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (h : a ≤ b) : (N:ℝ)^a ≤ (N:ℝ)^b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

/-- Fewer types absorb the logarithm. -/
theorem fewer {b h k N : ℕ} (hb : 0 < b) (hk : 1 ≤ k) (kh : k < h) (hN : 1 ≤ N) :
    (2*threshold N)^(1/((b*(2*k) : ℕ):ℝ)) ≤ 16*(2*h) * (N:ℝ)^(-(1/((2*(b*(2*h-1)) : ℕ):ℝ))) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (k:ℝ) + 1 ≤ h := by exact_mod_cast kh
  have l : ((2*h-1 : ℕ):ℝ) = 2*h-1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  set e : ℝ := 1/(2*(2*h-1)) with he
  have d0 : (0:ℝ) < 2*(2*h-1) := by linarith
  have e0 : 0 < e := by positivity
  have e1 : e ≤ 1 := by rw [he, div_le_one d0]; linarith
  have t := threshold_le hN e0 e1
  have t0 := threshold_pos hN
  have x0 : (0:ℝ) < ((b*(2*k) : ℕ):ℝ) := by push_cast; positivity
  have x1 : (1:ℝ) ≤ ((b*(2*k) : ℕ):ℝ) := by
    have : 1 ≤ b*(2*k) := Nat.mul_pos hb (by omega)
    exact_mod_cast this
  set a := 1/((b*(2*k) : ℕ):ℝ) with ha
  have a0 : 0 < a := by positivity
  have a1 : a ≤ 1 := by rw [ha, div_le_one x0]; exact x1
  have c1 : 1 ≤ 8/e := by rw [le_div_iff₀ e0]; linarith
  have ce : 8/e = 16*(2*h-1) := by rw [he]; field_simp; ring
  calc (2*threshold N)^a ≤ (8/e * (N:ℝ)^(e-1/2))^a := by
        refine Real.rpow_le_rpow (by linarith) ?_ a0.le
        have : 2 * (4/e * (N:ℝ)^(e-1/2)) = 8/e * (N:ℝ)^(e-1/2) := by ring
        linarith
    _ = (8/e)^a * (N:ℝ)^((e-1/2)*a) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul N0.le]
    _ ≤ 16*(2*h) * (N:ℝ)^(-(1/((2*(b*(2*h-1)) : ℕ):ℝ))) := by
        refine mul_le_mul ?_ (power_le hN ?_) (Real.rpow_nonneg N0.le _) (by positivity)
        · calc (8/e)^a ≤ (8/e)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le c1 a1
            _ ≤ _ := by rw [Real.rpow_one, ce]; linarith
        · have r : ((2*(b*(2*h-1)) : ℕ):ℝ) = 2*(b*(2*h-1)) := by push_cast [l]; ring
          rw [r, ha, he]
          push_cast
          have w0 : (0:ℝ) < 2*h-1 := by linarith
          have w1 : 2*(h:ℝ)-1 ≠ 0 := w0.ne'
          have k0 : (0:ℝ) < k := by linarith
          have b0 : (0:ℝ) < b := by linarith
          have : (1/(2*(2*(h:ℝ)-1)) - 1/2) * (1/(b*(2*k))) = -((h-1)/(2*h-1)/(b*(2*k))) := by
            field_simp
            ring
          rw [this, neg_le_neg_iff, div_div, div_le_div_iff₀ (mul_pos two_pos (mul_pos b0 w0))
            (mul_pos w0 (by positivity))]
          have p : (0:ℝ) < b*(2*h-1) := mul_pos (by linarith) (by linarith)
          nlinarith

/-- Tails with a logarithm in the exponent. -/
theorem gauss_tail {N : ℕ} (hN : 1 ≤ N) (C₀ : ℝ) :
    Real.exp (-2*(Real.log (2*N) - C₀)^2) ≤ Real.exp (9/8+3*C₀) / (N:ℝ)^3 ∧
      (Real.log (2*N) ≤ C₀ → 1 ≤ Real.exp (9/8+3*C₀) / (N:ℝ)^3) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have p : Real.exp (3*Real.log (2*N)) = (2*N)^3 := by
    rw [show 3*Real.log (2*(N:ℝ)) = ((3:ℕ):ℝ) * Real.log (2*N) by norm_num, Real.exp_natCast_mul,
      Real.exp_log (by positivity)]
  have q : (N:ℝ)^3 ≤ Real.exp (3*Real.log (2*N)) := by
    rw [p]; exact pow_le_pow_left₀ N0.le (by linarith) 3
  have n3 : (0:ℝ) < (N:ℝ)^3 := by positivity
  constructor
  · rw [le_div_iff₀ n3]
    refine (mul_le_mul_of_nonneg_left q (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg (Real.log (2*N) - C₀ - 3/4)]
  · intro h
    rw [le_div_iff₀ n3, one_mul]
    exact q.trans (Real.exp_le_exp.mpr (by linarith))

theorem gauss_small {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : 0 < h) :
    Real.exp (-2*(Real.log (2*N)/h)^2) ≤ Real.exp (9/8*h^2) / (N:ℝ)^3 := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have p : Real.exp (3*Real.log (2*N)) = (2*N)^3 := by
    rw [show 3*Real.log (2*(N:ℝ)) = ((3:ℕ):ℝ) * Real.log (2*N) by norm_num, Real.exp_natCast_mul,
      Real.exp_log (by positivity)]
  have q : (N:ℝ)^3 ≤ Real.exp (3*Real.log (2*N)) := by
    rw [p]; exact pow_le_pow_left₀ N0.le (by linarith) 3
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left q (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  set y := Real.log (2*(N:ℝ))/h with hy
  have e : Real.log (2*(N:ℝ)) = y*h := by rw [hy]; field_simp
  rw [e]
  nlinarith [sq_nonneg (y - 3/4*h)]

/-- The exponential of a small power. -/
theorem quarter {N : ℕ} (hN : 1 ≤ N) :
    N * Real.exp (-2*((N:ℝ)^(1/8:ℝ))^2) ≤ (Nat.factorial 16 : ℝ) / (N:ℝ)^3 := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  set y := ((N:ℝ)^(1/8:ℝ))^2 with hy
  have y0 : 0 < y := by positivity
  have y4 : y^4 = N := by
    rw [hy, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul N0.le]; norm_num
  have h := Real.pow_div_factorial_le_exp (2*y) (by positivity) 16
  have f0 : (0:ℝ) < (Nat.factorial 16 : ℝ) := by positivity
  rw [div_le_iff₀ f0] at h
  have e : (N:ℝ)^4 ≤ (2*y)^16 := by
    rw [← y4, ← pow_mul]
    exact pow_le_pow_left₀ y0.le (by linarith) 16
  rw [le_div_iff₀ (by positivity)]
  have : Real.exp (-2*y) * Real.exp (2*y) = 1 := by rw [← Real.exp_add]; simp
  calc _ = Real.exp (-2*y) * (N:ℝ)^4 := by ring
    _ ≤ Real.exp (-2*y) * (Real.exp (2*y) * (Nat.factorial 16 : ℝ)) :=
        mul_le_mul_of_nonneg_left (e.trans h) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, this, one_mul]

/-- A power below a line. -/
theorem below_line {a y y₀ : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (hy : 0 ≤ y) (h₀ : 0 < y₀) :
    y^a ≤ y₀^a * (1 + y/y₀) := by
  have q : 0 ≤ y/y₀ := by positivity
  have : y = y₀ * (y/y₀) := by field_simp
  conv_lhs => rw [this, Real.mul_rpow h₀.le q]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h₀.le _)
  calc (y/y₀)^a ≤ (1+y/y₀)^a := Real.rpow_le_rpow q (by linarith) a0
    _ ≤ (1+y/y₀)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) a1
    _ = _ := Real.rpow_one _

/-- Moves inside a component, one type. -/
theorem inside_one {N : ℕ} (hN : 1 ≤ N) {b : ℕ} (hb : 0 < b) :
    (N:ℝ)^(1/8:ℝ) * threshold N^2 ≤ 1024 * (N:ℝ)^(-(1/((2*b : ℕ):ℝ))) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have t := threshold_le hN (e := 1/8) (by norm_num) (by norm_num)
  have t0 := threshold_pos hN
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  norm_num at t
  calc _ ≤ (N:ℝ)^(1/8:ℝ) * (32 * (N:ℝ)^(-(3/8):ℝ))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0.le t 2) (Real.rpow_nonneg N0.le _)
    _ = 1024 * (N:ℝ)^(-(5/8):ℝ) := by
        have : ((N:ℝ)^(-(3/8):ℝ))^2 = (N:ℝ)^(-(3/4):ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul N0.le]; norm_num
        rw [mul_pow, this, show (-(5/8):ℝ) = 1/8 + -(3/4) by norm_num, Real.rpow_add N0]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (power_le hN ?_) (by norm_num)
        rw [neg_le_neg_iff]
        have : 1/((2*b : ℕ):ℝ) ≤ 1/2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by push_cast; linarith)
        linarith

/-- Moves inside a component, more types. -/
theorem inside_more {N : ℕ} (hN : 1 ≤ N) {L : ℕ} (hL : 2 ≤ L) :
    (N:ℝ)^(1/8:ℝ) * threshold N ≤ 32 * (N:ℝ)^(-(1/((2*L : ℕ):ℝ))) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have t := threshold_le hN (e := 1/8) (by norm_num) (by norm_num)
  have L1 : (2:ℝ) ≤ L := by exact_mod_cast hL
  norm_num at t
  calc _ ≤ (N:ℝ)^(1/8:ℝ) * (32 * (N:ℝ)^(-(3/8):ℝ)) :=
        mul_le_mul_of_nonneg_left t (Real.rpow_nonneg N0.le _)
    _ = 32 * (N:ℝ)^(-(1/4):ℝ) := by
        rw [show (-(1/4):ℝ) = 1/8 + -(3/8) by norm_num, Real.rpow_add N0]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (power_le hN ?_) (by norm_num)
        rw [neg_le_neg_iff]
        have : 1/((2*L : ℕ):ℝ) ≤ 1/4 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by push_cast; linarith)
        linarith

end LostFit
