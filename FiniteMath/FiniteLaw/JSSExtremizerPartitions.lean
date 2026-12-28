module

public import FiniteMath.FiniteLaw.JSSExtremizerAffine

@[expose] public section

/-!
# Strict collision-moment gaps between separate copy blocks

A finite covariance identity proves c_a c_b ≤ c_(a+b), strictly when
a,b>0 and two positive atoms have different weights. This gives a finite
partition margin for a fixed total codimension.
-/

noncomputable section
namespace JSS.Extremizer
open Finset

section Covariance
variable {A : Type*} [Fintype A]

theorem covariance_identity (p f g : A → ℝ) (hs : ∑ x, p x = 1) :
    (∑ x, ∑ y, p x * p y * (f x - f y) * (g x - g y)) =
      2 * ((∑ x, p x * (f x * g x)) - (∑ x, p x * f x) * ∑ x, p x * g x) := by
  have he (x y : A) : p x * p y * (f x - f y) * (g x - g y) =
      (p x * (f x * g x)) * p y + p x * (p y * (f y * g y)) -
        (p x * f x) * (p y * g y) - (p x * g x) * (p y * f y) := by ring
  simp_rw [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hs]
  ring

omit [Fintype A] in
private theorem power_covariance_nonneg (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (a b : ℕ) (x y : A) :
    0 ≤ μ x * μ y * (μ x ^ a - μ y ^ a) * (μ x ^ b - μ y ^ b) := by
  have hprod : 0 ≤ (μ x ^ a - μ y ^ a) * (μ x ^ b - μ y ^ b) := by
    rcases le_total (μ x) (μ y) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (hμ x) h _))
        (sub_nonpos.mpr (pow_le_pow_left₀ (hμ x) h _))
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (hμ y) h _))
        (sub_nonneg.mpr (pow_le_pow_left₀ (hμ y) h _))
  simpa only [mul_assoc] using mul_nonneg (mul_nonneg (hμ x) (hμ y)) hprod

private theorem weighted_power (μ : A → ℝ) (a : ℕ) :
    (∑ x, μ x * μ x ^ a) = collision μ a := by
  simp only [collision, pow_succ']

private theorem weighted_two_powers (μ : A → ℝ) (a b : ℕ) :
    (∑ x, μ x * (μ x ^ a * μ x ^ b)) = collision μ (a + b) := by
  simp only [collision, pow_succ', pow_add]

theorem collision_mul_le (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1) (a b : ℕ) :
    collision μ a * collision μ b ≤ collision μ (a + b) := by
  have he := covariance_identity μ (fun x => μ x ^ a) (fun x => μ x ^ b) hs
  rw [weighted_power, weighted_power, weighted_two_powers] at he
  have hn : 0 ≤ ∑ x, ∑ y, μ x * μ y * (μ x ^ a - μ y ^ a) * (μ x ^ b - μ y ^ b) :=
    sum_nonneg (fun x _ => sum_nonneg (fun y _ => power_covariance_nonneg μ hμ a b x y))
  linarith

/-- Nonuniformity means unequal weights at two positive atoms, rather
than merely the presence of an unused field element of mass zero. -/
theorem collision_mul_lt (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, 0 < μ x ∧ 0 < μ y ∧ μ x ≠ μ y)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    collision μ a * collision μ b < collision μ (a + b) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hn
  have hd : 0 < (μ x ^ a - μ y ^ a) * (μ x ^ b - μ y ^ b) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (pow_lt_pow_left₀ h hx.le ha.ne'))
        (sub_neg.mpr (pow_lt_pow_left₀ h hx.le hb.ne'))
    · exact mul_pos
        (sub_pos.mpr (pow_lt_pow_left₀ h hy.le ha.ne'))
        (sub_pos.mpr (pow_lt_pow_left₀ h hy.le hb.ne'))
  have ht : 0 < μ x * μ y * (μ x ^ a - μ y ^ a) * (μ x ^ b - μ y ^ b) := by
    simpa only [mul_assoc] using mul_pos (mul_pos hx hy) hd
  have hrow : μ x * μ y * (μ x ^ a - μ y ^ a) * (μ x ^ b - μ y ^ b) ≤
      ∑ z, μ x * μ z * (μ x ^ a - μ z ^ a) * (μ x ^ b - μ z ^ b) :=
    single_le_sum (fun z _ => power_covariance_nonneg μ hμ a b x z) (mem_univ y)
  have hall : (∑ z, μ x * μ z * (μ x ^ a - μ z ^ a) * (μ x ^ b - μ z ^ b)) ≤
      ∑ u, ∑ z, μ u * μ z * (μ u ^ a - μ z ^ a) * (μ u ^ b - μ z ^ b) :=
    single_le_sum (fun u _ => sum_nonneg (fun z _ => power_covariance_nonneg μ hμ a b u z))
      (mem_univ x)
  have hpos := ht.trans_le (hrow.trans hall)
  have he := covariance_identity μ (fun x => μ x ^ a) (fun x => μ x ^ b) hs
  rw [weighted_power, weighted_power, weighted_two_powers] at he
  linarith

/-- For fixed d, all nontrivial binary splits have a common positive gap.
Any partition into more blocks can be reduced to such a split by the
preceding non-strict product inequality. -/
theorem binary_partition_gap (μ : A → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, 0 < μ x ∧ 0 < μ y ∧ μ x ≠ μ y) (d : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ a : Fin (d + 1), 0 < a.val → a.val < d →
      collision μ a.val * collision μ (d - a.val) ≤ collision μ d - η := by
  obtain ⟨η, hη, he⟩ := finite_strict_gap
    (fun a : Fin (d + 1) => collision μ a.val * collision μ (d - a.val))
    (collision μ d) (fun a => ¬ (0 < a.val ∧ a.val < d)) (by
      intro a ha
      push Not at ha
      have h := collision_mul_lt μ hμ hs hn ha.1 (by omega : 0 < d - a.val)
      simpa only [Nat.add_sub_of_le ha.2.le] using h)
  exact ⟨η, hη, fun a ha had => he a (not_not.mpr ⟨ha, had⟩)⟩

end Covariance
end JSS.Extremizer
