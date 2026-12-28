module

public import FiniteMath.ExactWalk.ExchangeBase

@[expose] public section

/-!
# Two powers of the binary Fourier factors

The two signs split the squared mass exactly. The fourth powers admit a
uniform bound by the fourth power of the lazy characteristic.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

private theorem factor_plus_sq {z : ℂ} (hz : ‖z‖ = 1) :
    factor z 1 ^ 2 = (1 + z.re) / 2 := by
  have hn : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  rw [factor, mul_one, norm_div, div_pow, Complex.norm_ofNat, Complex.sq_norm,
    Complex.normSq_add, Complex.normSq_one, hn, one_mul, Complex.conj_re]
  ring

private theorem factor_minus_sq {z : ℂ} (hz : ‖z‖ = 1) :
    factor z (-1) ^ 2 = (1 - z.re) / 2 := by
  simpa only [factor, mul_neg, mul_one, Complex.neg_re, sub_eq_add_neg] using
    factor_plus_sq (z := -z) (by rwa [norm_neg])

theorem factor_pair {z : ℂ} (hz : ‖z‖ = 1) :
    factor z 1 ^ 2 + factor z (-1) ^ 2 = 1 := by
  rw [factor_plus_sq hz, factor_minus_sq hz]
  ring

theorem factor_fourth {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ 1 / 32) {z : ℂ} (hz : ‖z‖ = 1) :
    factor z 1 ^ 4 + factor z (-1) ^ 4 ≤ kernel p z ^ 4 := by
  have hr := (Complex.abs_re_le_norm z).trans_eq hz
  have ht : 0 ≤ 1 - z.re ^ 2 := by
    nlinarith only [(sq_le_sq.mpr (show |z.re| ≤ |(1 : ℝ)| by simpa using hr))]
  have hk := kernel_nonneg hp hle z
  calc
    _ = 1 - (1 - z.re ^ 2) / 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul,
        factor_plus_sq hz, factor_minus_sq hz]
      ring
    _ ≤ 4 * kernel p z - 3 := by
      unfold kernel
      nlinarith only [mul_le_mul_of_nonneg_right hle ht]
    _ ≤ kernel p z ^ 4 := by
      nlinarith only [hk, sq_nonneg (kernel p z ^ 2 - 1), sq_nonneg (kernel p z - 1)]

end LazyWalk.Exact
