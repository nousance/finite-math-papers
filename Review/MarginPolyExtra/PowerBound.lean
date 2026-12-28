module

public import Review.MarginPolyExtra.EnvelopeBound

@[expose] public section

/-! # The normalized envelope, integrated at the two required powers -/

noncomputable section
namespace MarginPoly.Sharp
open Finset MarginCost MarginGood MeasureTheory
open scoped Real Classical

variable {n d j : ℕ} {η p c : ℝ}

lemma denom_lower (hn : 1000 ≤ n) (lg : 200 ≤ Real.log n) (hη : 0 < η)
    (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hd : (d : ℝ) = p * n) (big : 8 ≤ η * n)
    (h : mass p n d ^ n ≤ denom n d) :
    Real.exp (-(0.51 * n * Real.log n)) ≤ denom n d := by
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have m0 := mass_pos hη p1 p2 hd
  have w0 := width_pos hη p1 p2 n0
  have l := Real.log_le_log (inv_pos.2 w0) (mass_width n0 hη p1 p2 hd)
  rw [Real.log_inv, Real.log_mul (by positivity) m0.ne', Real.log_exp] at l
  have w := Real.log_le_log w0 (width_le p n)
  rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) nr.ne'] at w
  have e : 2 / η / (n : ℝ) ≤ 1 / 2 := by rw [div_div, div_le_iff₀ (by positivity)]; linarith
  have r : -(0.51 * Real.log n) ≤ Real.log (mass p n d) := by linarith [Real.log_two_lt_d9]
  refine le_trans ?_ h
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left r nr.le]

lemma small_additive (hn : 1000 ≤ n) (hj : 0.16 * n ≤ (j : ℝ))
    (hP : Real.exp (-(0.51 * n * Real.log n)) ≤ denom n d) :
    1 / (n : ℝ) * (((n : ℝ) ^ 5)⁻¹) ^ j ≤ denom n d := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  refine le_trans ?_ hP
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    one_div, Real.log_inv, Real.log_pow, Real.log_inv, Real.log_pow]
  push_cast
  have lg := Real.log_natCast_nonneg n
  linarith [mul_le_mul_of_nonneg_right hj lg, mul_nonneg n0.le lg]

lemma shift_integral (p : ℝ) (n j : ℕ) :
    (∫ y : Fin n → T, decay p y ^ j) = side n (slope p n * j) := by
  unfold side decay
  congr 1; funext y
  rw [← Real.exp_natCast_mul]
  congr 1; ring

def factor (η c : ℝ) := Real.exp (cost η) * (2 * Real.exp 8) * Real.exp (cost η) / c

lemma factor_pos (η : ℝ) (hc : 0 < c) : 0 < factor η c := by unfold factor; positivity

lemma leading_integral (hn : 1000 ≤ n) (hη : 0 < η)
    (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hd : (d : ℝ) = p * n)
    (big : 8 ≤ η * n) (hj : 0.16 * n ≤ (j : ℝ)) (jn : j ≤ n)
    (hc : 0 < c) (hD : c * n * mass p n d ^ n ≤ denom n d) :
    Real.exp (cost η / n) ^ j * side n (slope p n * j) ≤ factor η c * ratio n j ^ n * denom n d := by
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  have r := ratio_pos n j
  have m0 := mass_pos hη p1 p2 hd
  have v0 : 0 ≤ slope p n := (by positivity : 0 ≤ η / 4).trans (slope_pos n0 hη p1 p2 big)
  have v1 : slope p n ≤ 1 := by
    unfold slope
    linarith [variance_upper p, show 0 < (2 : ℝ) / n by positivity]
  have sv := side_sharp (mul_nonneg v0 (Nat.cast_nonneg j)) n1
    ((mul_le_of_le_one_left (Nat.cast_nonneg j) v1).trans (Nat.cast_le.2 jn))
  have ws := J_side n0 hη p1 p2 hd big hj jn
  have e : Real.exp (cost η / n) ^ n = Real.exp (cost η) := by
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ nr.ne']
  have e' : Real.exp (cost η / n) ^ j ≤ Real.exp (cost η) :=
    (pow_le_pow_right₀ (Real.one_le_exp (by unfold cost; positivity)) jn).trans e.le
  have a := pow_le_pow_left₀ (J_nonneg _) ws n
  rw [mul_pow, e, mul_pow] at a
  calc _ ≤ Real.exp (cost η) * (2 * Real.exp 8 * n *
        (Real.exp (cost η) * (ratio n j ^ n * mass p n d ^ n))) :=
          mul_le_mul e' (sv.trans (mul_le_mul_of_nonneg_left a (by positivity)))
            (side_nonneg _ _) (Real.exp_pos _).le
    _ = factor η c * ratio n j ^ n * (c * n * mass p n d ^ n) := by
        unfold factor; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (mul_nonneg (factor_pos _ hc).le (by positivity))

theorem envelope_integral (hn : 1000 ≤ n) (hη : 0 < η)
    (p1 : η ≤ p) (p2 : p ≤ 1 - η) (hd : (d : ℝ) = p * n)
    (big : 8 ≤ η * n) (lg : 40 * Real.log n ≤ η * n)
    (hj : 0.16 * n ≤ (j : ℝ)) (jn : j ≤ n)
    (hc : 0 < c) (hD : c * n * mass p n d ^ n ≤ denom n d)
    (hP : Real.exp (-(0.51 * n * Real.log n)) ≤ denom n d) :
    (∫ y : Fin n → T, envelope p d y ^ j) ≤
      Real.exp 1 * (factor η c * ratio n j ^ n + 1) * denom n d := by
  have n0 : 0 < n := by omega
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  let α := Real.exp (cost η / n)
  let z := 1 / (n : ℝ) * (((n : ℝ) ^ 5)⁻¹) ^ j
  have z0 : 0 ≤ z := by unfold z; positivity
  have e : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc _ ≤ Real.exp (1 / n) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) _
      _ = _ := by rw [← Real.exp_natCast_mul]; field_simp
  have pt (y : Fin n → T) :
      envelope p d y ^ j ≤ Real.exp 1 * (α ^ j * decay p y ^ j + z) := by
    have x0 : 0 < α * decay p y := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    refine (pow_le_pow_left₀ (envelope_pos hη p1 p2 hd y) (envelope_bound hn hη p1 p2 hd big lg y) j).trans ?_
    rw [← mul_pow]
    refine (weighted_pow (by positivity : 0 < 1 / (n : ℝ)) x0.le (by positivity) jn).trans ?_
    exact mul_le_mul_of_nonneg_right e (add_nonneg (pow_nonneg x0.le _) z0)
  calc _ ≤ ∫ y : Fin n → T, Real.exp 1 * (α ^ j * decay p y ^ j + z) :=
          integral_mono (integrable_of_continuous (by fun_prop)) (integrable_of_continuous (by fun_prop)) pt
    _ = Real.exp 1 * (α ^ j * side n (slope p n * j) + z) := by
          rw [integral_const_mul, integral_add (integrable_of_continuous (by fun_prop)) (integrable_const _),
            integral_const_mul, shift_integral]
          simp
    _ ≤ Real.exp 1 * (factor η c * ratio n j ^ n * denom n d + denom n d) :=
          mul_le_mul_of_nonneg_left (add_le_add (leading_integral hn hη p1 p2 hd big hj jn hc hD)
            (small_additive hn hj hP)) (by positivity)
    _ = _ := by ring

end MarginPoly.Sharp
