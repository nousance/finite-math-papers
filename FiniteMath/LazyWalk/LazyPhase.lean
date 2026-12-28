module

public import FiniteMath.LazyWalk.LazyBase
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An elementary bound on a pair of phases

For a complex number z on the unit circle the lazy characteristic
at z squared is a nonnegative real. It simultaneously bounds
both possible parity signs of the fair-bit characteristic at z.
-/

noncomputable section
namespace LazyWalk
open Finset
open scoped Classical BigOperators ComplexConjugate

variable {p : ℝ} {z : ℂ}

lemma bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  revert x
  decide

lemma sum_bits {M : Type*} [AddCommMonoid M] (f : Bit → M) :
    ∑ x, f x = f 0 + f 1 := by
  rw [show (univ : Finset Bit) = {0, 1} by decide]
  simp

lemma bit_add_self (x : Bit) : x + x = 0 := by
  revert x
  decide

lemma weight_nonneg (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (x : Step) : 0 ≤ weight p x := by
  cases x <;> simp only [weight] <;> linarith

lemma weight_sum (p : ℝ) : ∑ x, weight p x = 1 := by
  rw [Fintype.sum_option, sum_bits]
  simp only [weight]
  ring

def kernel (p : ℝ) (z : ℂ) : ℝ := 1 - 4 * p * (1 - z.re ^ 2)

lemma kernel_nonneg (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (z : ℂ) : 0 ≤ kernel p z := by
  unfold kernel
  nlinarith [mul_nonneg hp (sq_nonneg z.re)]

/-- Real form of the lazy characteristic for the two-step argument. -/
lemma kernel_complex (p : ℝ) (hz : ‖z‖ = 1) :
    (kernel p z : ℂ) = (1 - 2 * p : ℂ) + p * (conj z) ^ 2 + p * z ^ 2 := by
  have hn := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at hn
  apply Complex.ext
  · simp only [kernel, sq, Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat]
    linear_combination -2*p * hn
  · simp only [sq, Complex.ofReal_im, Complex.ofReal_re, Complex.add_im, Complex.sub_im,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring

lemma kernel_plus (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (hz : ‖z‖ = 1) :
    ‖1 + z‖ ^ 2 ≤ 4 * kernel p z ^ 2 := by
  have hr := (Complex.abs_re_le_norm z).trans_eq hz
  have hpos : 0 ≤ 1 - z.re := sub_nonneg.mpr (le_of_abs_le hr)
  have hbound : 16*p*(1+z.re) ≤ 1 := by
    nlinarith [mul_nonneg hp hpos]
  have hn := Complex.sq_norm z
  rw [hz, one_pow] at hn
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, ← hn, one_mul, Complex.conj_re]
  unfold kernel
  nlinarith [mul_nonneg hpos (sub_nonneg.mpr hbound), sq_nonneg (4*p*(1-z.re^2))]

lemma kernel_minus (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (hz : ‖z‖ = 1) :
    ‖1 - z‖ ^ 2 ≤ 4 * kernel p z ^ 2 := by
  simpa only [kernel, Complex.neg_re, neg_sq, sub_eq_add_neg] using
    kernel_plus hp hle (show ‖-z‖ = 1 by rwa [norm_neg])

/-- Add the squared norms at the two points interchanged by an involution. -/
lemma kernel_pair (hp : 0 ≤ p) (hle : p ≤ 1 / 32) (hz : ‖z‖ = 1) (a b : ℂ) :
    ‖a + z * b‖ ^ 2 + ‖b + z * a‖ ^ 2 ≤
      4 * kernel p z ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have he := parallelogram_law_with_norm ℂ (a + z*b) (b + z*a)
  rw [show a + z*b + (b + z*a) = (1 + z)*(a+b) by ring,
      show a + z*b - (b + z*a) = (1 - z)*(a-b) by ring,
      norm_mul, norm_mul, mul_pow, mul_pow] at he
  have h := add_le_add
    (mul_le_mul_of_nonneg_right (kernel_plus hp hle hz) (sq_nonneg ‖a+b‖))
    (mul_le_mul_of_nonneg_right (kernel_minus hp hle hz) (sq_nonneg ‖a-b‖))
  rw [← mul_add, parallelogram_law_with_norm ℂ] at h
  linarith

lemma kernel_char {H : Type*} [AddCommGroup H] [Finite H]
    (p : ℝ) (χ : AddChar H ℂ) (y : H) :
    (kernel p (χ y) : ℂ) = ∑ t, (weight p t : ℂ) * χ ((2 : ℕ) • (jump t • y)) := by
  rw [kernel_complex p (χ.norm_apply y), Fintype.sum_option, sum_bits]
  have h0 : sign 0 = -1 := by decide
  have h1 : sign 1 = 1 := by decide
  simp only [h0, h1, jump, weight, zero_zsmul, smul_zero, AddChar.map_zero_eq_one,
    neg_smul, one_zsmul, AddChar.map_nsmul_eq_pow, AddChar.map_neg_eq_conj]
  push_cast
  ring

end LazyWalk
