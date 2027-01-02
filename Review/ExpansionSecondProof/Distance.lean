module

public import Review.ExpansionSecondProof.Laws
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-! # Distance to the nearest integer and transforms at real frequencies -/

noncomputable section
namespace FiniteMath.SecondTerm

open Finset
open ZMod (stdAddChar)
open scoped Classical

/-- The distance to the nearest integer. -/
def far (x : ℝ) : ℝ := |x - round x|

theorem sin_sq_round (x : ℝ) : Real.sin (Real.pi * x) ^ 2 = Real.sin (Real.pi * (x - round x)) ^ 2 := by
  have h : Real.pi * (x - round x) = Real.pi * x - (round x : ℤ) * Real.pi := by ring
  have h₁ : ((-1:ℝ) ^ (round x)) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  rw [h, Real.sin_sub_int_mul_pi, mul_pow, h₁, one_mul]

theorem sin_sq_le_far (x : ℝ) : Real.sin (Real.pi * x) ^ 2 ≤ Real.pi ^ 2 * far x ^ 2 := by
  rw [sin_sq_round, ← mul_pow, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans_eq ?_) 2
  rw [abs_mul, abs_of_pos Real.pi_pos]; rfl

theorem far_le_sin_sq (x : ℝ) : 4 * far x ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
  rw [sin_sq_round]
  have h₁ : |x - round x| ≤ 1/2 := abs_sub_round x
  have h₂ : |Real.pi * (x - round x)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have h₃ := Real.mul_abs_le_abs_sin h₂
  have h₄ : 2 / Real.pi * |Real.pi * (x - round x)| = 2 * far x := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    unfold far
    field_simp
  rw [h₄] at h₃
  rw [← sq_abs (Real.sin _)]
  calc 4 * far x ^ 2 = (2 * far x) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) h₃ 2

variable {q : ℕ} [NeZero q]

theorem char_int (k : ℤ) : (stdAddChar (k : ZMod q) : ℂ) =
    Complex.exp (((2 * Real.pi * ((k:ℝ) / q) : ℝ) : ℂ) * Complex.I) := by
  rw [ZMod.stdAddChar_coe]
  congr 1
  push_cast; ring

theorem sn_int (k : ℤ) : sn (k : ZMod q) = Real.sin (Real.pi * ((k:ℝ) / q)) ^ 2 := by
  unfold sn
  rw [char_int, Complex.exp_ofReal_mul_I_re,
    show 2 * Real.pi * ((k:ℝ) / q) = 2 * (Real.pi * ((k:ℝ)/q)) by ring, Real.cos_two_mul, Real.sin_sq]
  ring

/-- The transform at a real frequency. -/
def transform (l : Fin 5 → ℝ) (t : ℝ) : ℂ :=
  ∑ a, (l a : ℂ) * Complex.exp (((2 * Real.pi * (t * val a) : ℝ) : ℂ) * Complex.I)

theorem phi_int (l : Fin 5 → ℝ) (k : ℤ) : phi l (k : ZMod q) = transform l ((k:ℝ) / q) := by
  unfold phi transform
  refine sum_congr rfl fun a _ => ?_
  have : ((val a : ZMod q) * (k : ZMod q)) = ((k * val a : ℤ) : ZMod q) := by push_cast; ring
  rw [this, char_int]
  congr 4
  push_cast; ring

theorem mild_of_transform {l : Fin 5 → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, ‖transform l t‖ ≤ Real.exp (-(a * far (2*t) ^ 2))) :
    Mild (a / Real.pi ^ 2) l := by
  intro q _ t
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t
  rw [phi_int]
  refine (h _).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have h₁ : (2 * (k : ZMod q)) = ((2 * k : ℤ) : ZMod q) := by push_cast; ring
  rw [h₁, sn_int]
  have h₂ := sin_sq_le_far (((2*k : ℤ) : ℝ) / q)
  have h₃ : (2 * ((k:ℝ) / q)) = ((2*k : ℤ) : ℝ) / q := by push_cast; ring
  rw [h₃, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h₂ ha]

/-- The transform of a sum of cosine and sine. -/
theorem transform_val (l : Fin 5 → ℝ) (t : ℝ) : transform l t =
    ((l 0 + (l 1 + l 2) * Real.cos (2 * Real.pi * t) +
      (l 3 + l 4) * Real.cos (2 * (2 * Real.pi * t)) : ℝ) : ℂ) +
    (((l 1 - l 2) * Real.sin (2 * Real.pi * t) +
      (l 3 - l 4) * Real.sin (2 * (2 * Real.pi * t)) : ℝ) : ℂ) * Complex.I := by
  have e (x : ℝ) : Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  unfold transform
  simp only [e]
  have h₁ : (2 * Real.pi * (t * (val 1 : ℤ)) : ℝ) = 2 * Real.pi * t := by simp [val]
  have h₂ : (2 * Real.pi * (t * (val 2 : ℤ)) : ℝ) = -(2 * Real.pi * t) := by simp [val]
  have h₃ : (2 * Real.pi * (t * (val 3 : ℤ)) : ℝ) = 2 * (2 * Real.pi * t) := by simp [val]; ring
  have h₄ : (2 * Real.pi * (t * (val 4 : ℤ)) : ℝ) = -(2 * (2 * Real.pi * t)) := by simp [val]; ring
  have h₀ : (2 * Real.pi * (t * (val 0 : ℤ)) : ℝ) = 0 := by simp [val]
  rw [Fin.sum_univ_five, h₀, h₁, h₂, h₃, h₄]
  simp only [Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero]
  push_cast
  ring

theorem norm_transform_sq (l : Fin 5 → ℝ) (t : ℝ) : ‖transform l t‖ ^ 2 =
    (l 0 + (l 1 + l 2) * Real.cos (2 * Real.pi * t) +
      (l 3 + l 4) * Real.cos (2 * (2 * Real.pi * t))) ^ 2 +
    ((l 1 - l 2) * Real.sin (2 * Real.pi * t) + (l 3 - l 4) * Real.sin (2 * (2 * Real.pi * t))) ^ 2 := by
  rw [transform_val, Complex.sq_norm, Complex.normSq_add_mul_I]

theorem transform_le {l : Fin 5 → ℝ} {t : ℝ}
    (h : ‖transform l t‖ ^ 2 ≤ 1 - 1/4 * Real.sin (2 * Real.pi * t) ^ 2) :
    ‖transform l t‖ ≤ Real.exp (-(1/2 * far (2*t) ^ 2)) := by
  have h₁ := far_le_sin_sq (2*t)
  rw [show Real.pi * (2*t) = 2 * Real.pi * t by ring] at h₁
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [← Real.exp_natCast_mul]
  have h₂ := Real.add_one_le_exp (((2:ℕ):ℝ) * -(1/2 * far (2*t) ^ 2))
  push_cast at h₂ ⊢
  linarith

theorem transform_orig {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/10) (hδ : |δ| ≤ 1/10) (t : ℝ) :
    ‖transform (orig ρ δ) t‖ ≤ Real.exp (-(1/2 * far (2*t) ^ 2)) := by
  apply transform_le
  rw [norm_transform_sq]
  simp only [orig, Matrix.cons_val]
  have h₁ := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  set c := Real.cos (2 * Real.pi * t)
  set s := Real.sin (2 * Real.pi * t)
  have hδ' : δ^2 ≤ 1/100 := by
    have := abs_le.mp hδ; nlinarith
  have hs : 0 ≤ s^2 := sq_nonneg s
  have hc : c^2 = 1 - s^2 := by linarith
  have e₁ : (ρ + (1-ρ)*c)^2 ≤ ρ + (1-ρ)*c^2 := by nlinarith [mul_nonneg hρ (sub_nonneg.mpr (hρ'.trans (by norm_num : (1/10:ℝ) ≤ 1))), sq_nonneg (1-c)]
  have e₂ : ((1-ρ)*(2*δ)*s)^2 ≤ 1/25 * s^2 := by
    have h3 : (1-ρ)^2 ≤ 1 := by nlinarith
    have h4 : (1-ρ)^2 * (4*δ^2) ≤ 1/25 := by nlinarith [sq_nonneg (1-ρ), sq_nonneg δ]
    calc _ = ((1-ρ)^2 * (4*δ^2)) * s^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 hs
  have e₃ : (ρ + ((1-ρ)*(1/2+δ) + (1-ρ)*(1/2-δ)) * c + (0+0) * Real.cos (2 * (2 * Real.pi * t)))^2 =
      (ρ + (1-ρ)*c)^2 := by ring
  have e₄ : (((1-ρ)*(1/2+δ) - (1-ρ)*(1/2-δ)) * s + (0-0) * Real.sin (2 * (2 * Real.pi * t)))^2 =
      ((1-ρ)*(2*δ)*s)^2 := by ring
  rw [e₃, e₄]
  rw [hc] at e₁
  nlinarith

theorem transform_sparse {p : ℝ} (hp : 7/10 ≤ p) (hp' : p ≤ 19/20) (t : ℝ) :
    ‖transform (sparse p) t‖ ≤ Real.exp (-(1/50 * far (2*t) ^ 2)) := by
  have h₀ := far_le_sin_sq (2*t)
  rw [show Real.pi * (2*t) = 2 * Real.pi * t by ring] at h₀
  have h₁ := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have h₂ := Real.cos_two_mul (2 * Real.pi * t)
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [norm_transform_sq, ← Real.exp_natCast_mul]
  simp only [sparse, Matrix.cons_val]
  rw [h₂]
  set c := Real.cos (2 * Real.pi * t)
  set s := Real.sin (2 * Real.pi * t)
  have hc : c^2 = 1 - s^2 := by linarith
  have hs : 0 ≤ s^2 := sq_nonneg s
  have hs1 : s^2 ≤ 1 := by nlinarith [sq_nonneg c]
  rw [hc]
  have h₃ := Real.add_one_le_exp (((2:ℕ):ℝ) * -(1/50 * far (2*t) ^ 2))
  push_cast at h₃ ⊢
  refine le_trans ?_ h₃
  have e : (p + (0+0)*c + ((1-p)/2+(1-p)/2) * (2*(1-s^2)-1))^2 +
      ((0-0)*s + ((1-p)/2-(1-p)/2) * Real.sin (2*(2*Real.pi*t)))^2 = (1 - 2*(1-p)*s^2)^2 := by ring
  rw [e]
  have h₄ : 0 ≤ 1 - 2*(1-p)*s^2 := by nlinarith
  have h₅ : 1 - 2*(1-p)*s^2 ≤ 1 - 1/10 * s^2 := by nlinarith
  have h₆ : (1 - 2*(1-p)*s^2)^2 ≤ 1 - 1/10*s^2 := by nlinarith
  nlinarith

end FiniteMath.SecondTerm
end
