module

public import FiniteMath.FiniteLaw.JSSMaskBase

@[expose] public section

/-!
# Fourier smoothing of a subprobability

Only the graph and the target are averaged uniformly. Mask expectations
use their original real weights. The middle variance is centered at the
total mass of the first law, which can be strictly less than one.
-/

noncomputable section
namespace JSS.Weighted
open Finset
open scoped BigOperators Classical

variable {X Y H : Type*} [Fintype X] [Fintype Y] [Fintype H]
variable {μ : X → ℝ} {ν : Y → ℝ} {U ε ρ M : ℝ}

/-- Density relative to the uniform law on targets. -/
def density (μ : X → ℝ) (v : X → H) (z : H) : ℝ :=
  Fintype.card H * hitMass μ fun x => v x = z

lemma density_nonneg (hμ : ∀ x, 0 ≤ μ x) (v : X → H) (z : H) :
    0 ≤ density μ v z :=
  mul_nonneg (Nat.cast_nonneg _) (hitMass_nonneg hμ _)

lemma density_mean (μ : X → ℝ) (v : X → H) :
    𝔼 z, density μ v z = ∑ x, μ x := by
  unfold density hitMass
  rw [← mul_expect, Fintype.card_mul_expect, sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  simp [flag]

lemma density_moment (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x ≤ 1)
    (hU : 0 < U) (v : X → H) (h : ∀ z, density μ v z ≤ U) :
    𝔼 z, (density μ v z) ^ 2 ≤ U := by
  calc
    _ ≤ 𝔼 z, U * density μ v z := by
      apply expect_le_expect
      intro z _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h z) (density_nonneg hμ v z)
    _ = U * ∑ x, μ x := by rw [← mul_expect, density_mean]
    _ ≤ U := mul_le_of_le_one_right hU.le hmass

variable [AddCommGroup H]

/-- Convolution by the pushforward of the weighted mask under v. -/
def smear (ν : Y → ℝ) (v : Y → H) (f : H → ℝ) (z : H) : ℝ :=
  ∑ y, ν y * f (z - v y)

omit [Fintype H] in
lemma smear_le (hν : ∀ y, 0 ≤ ν y) (hsum : ∑ y, ν y = 1)
    (v : Y → H) {f : H → ℝ} (hf : ∀ z, f z ≤ U) (z : H) :
    smear ν v f z ≤ U := by
  calc
    _ ≤ ∑ y, ν y * U :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf _) (hν y)
    _ = U := by rw [← sum_mul, hsum, one_mul]

lemma smear_density (μ : X → ℝ) (ν : Y → ℝ) (v : X → H) (w : Y → H) :
    smear ν w (density μ v) =
      density (fun t : X × Y => μ t.1 * ν t.2) (fun t => v t.1 + w t.2) := by
  funext z
  simp only [smear, density, hitMass, Fintype.sum_prod_type, mul_sum, ← eq_sub_iff_add_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

lemma coeff_smear (ν : Y → ℝ) (v : Y → H) (f : H → ℝ) (ψ : AddChar H ℂ) :
    Smooth.coeff (smear ν v f) ψ = Smooth.coeff f ψ * ∑ y, (ν y : ℂ) * ψ (v y) := by
  simp only [Smooth.coeff, smear, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum]
  rw [expect_sum_comm]
  apply sum_congr rfl
  intro y _
  rw [expect_mul]
  apply Fintype.expect_equiv (Equiv.subRight (v y))
  intro z
  change (ν y : ℂ) * (f (z - v y) : ℂ) * ψ z =
    (f (z - v y) : ℂ) * ψ (z - v y) * ((ν y : ℂ) * ψ (v y))
  rw [mul_mul_mul_comm _ _ (ν y : ℂ), ← AddChar.map_add_eq_mul, sub_add_cancel]
  ring

/-- The zero Fourier coefficient cancels at the actual surviving mass M. -/
theorem middle_moment {v : Y → H} (hsum : ∑ y, ν y = 1)
    (hv : ∀ ψ : AddChar H ℂ, ψ ≠ 0 → ‖∑ y, (ν y : ℂ) * ψ (v y)‖ ≤ ρ)
    {f : H → ℝ} (hmean : 𝔼 z, f z = M) (hm : 𝔼 z, f z ^ 2 ≤ U) :
    𝔼 z, (smear ν v f z - M) ^ 2 ≤ ρ ^ 2 * U := by
  have hcoeff (ψ : AddChar H ℂ) :
      Smooth.coeff (fun z => smear ν v f z - M) ψ =
        Smooth.coeff f ψ * (∑ y, (ν y : ℂ) * ψ (v y)) - (M : ℂ) * (𝔼 z, ψ z) := by
    rw [← coeff_smear]
    simp only [Smooth.coeff, Complex.ofReal_sub, sub_mul, expect_sub_distrib, mul_expect]
  rw [← Smooth.parseval (fun z => smear ν v f z - M)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sq_nonneg ρ))
  rw [← Smooth.parseval, mul_sum]
  apply sum_le_sum
  intro ψ _
  rw [hcoeff]
  by_cases hψ : ψ = 0
  · have hc : Smooth.coeff f 0 = M := by
      simp only [Smooth.coeff, AddChar.zero_apply, mul_one, ← Complex.ofReal_expect, hmean]
    rw [hψ, hc]
    simp only [AddChar.zero_apply, mul_one, ← Complex.ofReal_sum, hsum, Complex.ofReal_one,
      Fintype.expect_const, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [AddChar.expect_eq_zero_iff_ne_zero.mpr hψ, mul_zero, sub_zero, norm_mul, mul_pow,
      mul_comm (ρ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv ψ hψ) _) (sq_nonneg _)

/-- Even at a translated target, exceeding one plus ε forces a deviation
of at least ε from any center M at most one. -/
theorem few_targets {f : H → ℝ} {R : ℝ} (hM : M ≤ 1) (hε : 0 < ε) (z : H)
    (hf : 𝔼 x, (f x - M) ^ 2 ≤ R) :
    pr (fun y => 1 + ε < f (z - y)) ≤ R / ε ^ 2 := by
  refine le_trans ?_ (Smooth.few_targets (f := fun x => f x - M + 1) hε z ?_)
  · apply Smooth.pr_mono
    intro y hy
    linarith
  · simpa only [add_sub_cancel_right] using hf

omit [Fintype H] in
/-- A large final density forces a large mass of hits on the exceptional set. -/
theorem many_hits (hν : ∀ y, 0 ≤ ν y) (hsum : ∑ y, ν y = 1)
    {f : H → ℝ} (hf : ∀ z, f z ≤ U) (hU : 0 < U) (hε : 0 < ε)
    (v : Y → H) (z : H) (h : 1 + 2 * ε < smear ν v f z) :
    ε / U < hitMass ν (fun y => 1 + ε < f (z - v y)) := by
  have hb : smear ν v f z ≤ 1 + ε + hitMass ν (fun y => 1 + ε < f (z - v y)) * U := by
    calc
      _ ≤ ∑ y, ν y * ((1 + ε) + flag (1 + ε < f (z - v y)) * U) := by
        apply sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (hν y)
        unfold flag
        split
        · rw [one_mul]
          linarith [hf (z - v y)]
        · rw [zero_mul, add_zero]
          exact le_of_not_gt ‹_›
      _ = _ := by
        unfold hitMass
        simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, hsum, one_mul]
  rw [div_lt_iff₀ hU]
  linarith

end JSS.Weighted
