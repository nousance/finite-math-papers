module

public import Review.RareZero.Rounding.Magic
public import Review.RareZero.Rounding.Threshold

@[expose] public section

/-!
# The integer vector at the concentration threshold

The full rounding result is applied to `(sqrt n / T) x`. The finite-law
threshold properties supply every small-ball hypothesis. No small-ball or
rounding result is assumed at this endpoint.
-/

namespace RareZero.Rounding
open Finset Tikhomirov
noncomputable section

variable {n : ℕ} {Ω : Type*} [Fintype Ω]
variable {μ : Ω → ℝ} {coeff : Ω → Fin n → ℝ}

structure ScaledVectorProperties (μ : Ω → ℝ) (coeff : Ω → Fin n → ℝ)
    (x : Fin n → ℝ) (L z : ℝ) (Y : Fin n → ℤ) : Prop where
  close : ∀ i, |Real.sqrt n / threshold μ coeff x L * x i - (Y i : ℝ)| ≤ 1
  smallBall : ∀ t : ℝ, Real.sqrt n ≤ t →
    prob μ (fun v => |linearSum (coeff v) (fun i => (Y i : ℝ)) -
      Real.sqrt n / threshold μ coeff x L * z| ≤ t) ≤
        20 * L * threshold μ coeff x L * t / Real.sqrt n
  levy_ge : (1 / 8 : ℝ) * L * threshold μ coeff x L ≤
    coefficientLevy μ coeff (fun i => (Y i : ℝ)) (Real.sqrt n)
  sum_close : |Real.sqrt n / threshold μ coeff x L * ∑ i, x i - ∑ i, (Y i : ℝ)| ≤
    Real.sqrt (12 * n / 11)

/-- The threshold-scaled rounded vector exists for every finite law of
bounded coefficient vectors. Coordinate independence is not required. -/
theorem scaledVector_exists (hμ : IsLaw μ) (hcoeff : ∀ v i, |coeff v i| ≤ 1)
    (hn : 0 < n) {L : ℝ} (hL : 1 ≤ L) (x : Fin n → ℝ) (z : ℝ) :
    ∃ Y : Fin n → ℤ, ScaledVectorProperties μ coeff x L z Y := by
  let T := threshold μ coeff x L
  have hLpos : 0 < L := by linarith
  have hTpos : 0 < T := threshold_pos hμ hLpos x
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hapos : 0 < Real.sqrt n / T := div_pos hsq hTpos
  have haT : Real.sqrt n / T * T = Real.sqrt n := div_mul_cancel₀ _ hTpos.ne'
  have hyp : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob μ (fun v => |linearSum (coeff v) (fun i => Real.sqrt n / T * x i) -
        Real.sqrt n / T * z| ≤ t) ≤ (L * T / Real.sqrt n) * t := by
    intro t ht
    have hu : threshold μ coeff x L ≤ t / (Real.sqrt n / T) := by
      change T ≤ t / (Real.sqrt n / T)
      rw [le_div_iff₀' hapos, haT]
      exact ht
    have h1 := coefficientLevy_le_of_threshold_le hμ hL x hu
    have he : prob μ (fun v =>
        |linearSum (coeff v) (fun i => Real.sqrt n / T * x i) - Real.sqrt n / T * z| ≤ t) =
        prob μ (fun v => |linearSum (coeff v) x - z| ≤ t / (Real.sqrt n / T)) := by
      apply prob_congr
      intro v
      rw [linearSum_const_mul, ← mul_sub, abs_mul, abs_of_pos hapos, le_div_iff₀' hapos]
    rw [he]
    refine (prob_le_levy _ _ _ _).trans (h1.trans (le_of_eq ?_))
    rw [div_div_eq_mul_div]
    ring
  obtain ⟨Y, hclose, hsmall, hlevy, hsum⟩ := magicVector_explicit hμ hcoeff
    (fun i => Real.sqrt n / T * x i) (L := L * T / Real.sqrt n)
    (Real.sqrt n / T * z) (by positivity) hyp
  refine ⟨Y, hclose, ?_, ?_, ?_⟩
  · intro t ht
    change prob μ (fun v => |linearSum (coeff v) (fun i => (Y i : ℝ)) -
      Real.sqrt n / T * z| ≤ t) ≤ 20 * L * T * t / Real.sqrt n
    exact (hsmall t ht).trans_eq (by ring)
  · have hscale : coefficientLevy μ coeff (fun i => Real.sqrt n / T * x i) (Real.sqrt n) =
        coefficientLevy μ coeff x T := by
      unfold coefficientLevy
      have hf : (fun v => linearSum (coeff v) (fun i => Real.sqrt n / T * x i)) =
          fun v => Real.sqrt n / T * linearSum (coeff v) x := by
        funext v
        exact linearSum_const_mul (coeff v) x (Real.sqrt n / T)
      rw [hf]
      have h := levy_const_mul μ (fun v => linearSum (coeff v) x) hapos.ne' T
      rwa [abs_of_pos hapos, haT] at h
    rw [hscale] at hlevy
    have hT := mul_threshold_le_coefficientLevy (coeff := coeff) hμ hLpos.le x
    change (1 / 8 : ℝ) * L * T ≤ _
    calc
      _ = (1 / 8 : ℝ) * (L * T) := by ring
      _ ≤ (1 / 8 : ℝ) * coefficientLevy μ coeff x T :=
        mul_le_mul_of_nonneg_left hT (by norm_num)
      _ ≤ _ := hlevy
  · change |Real.sqrt n / T * ∑ i, x i - ∑ i, (Y i : ℝ)| ≤ _
    simpa only [← mul_sum] using hsum

/-- The zero-centered form used for ternary kernel vectors. -/
theorem zero_centered_scaledVector_exists (hμ : IsLaw μ)
    (hcoeff : ∀ v i, |coeff v i| ≤ 1) (hn : 0 < n) {L : ℝ} (hL : 1 ≤ L)
    (x : Fin n → ℝ) :
    ∃ Y : Fin n → ℤ,
      (∀ i, |Real.sqrt n / threshold μ coeff x L * x i - (Y i : ℝ)| ≤ 1) ∧
      (∀ t : ℝ, Real.sqrt n ≤ t →
        prob μ (fun v => |linearSum (coeff v) (fun i => (Y i : ℝ))| ≤ t) ≤
          20 * L * threshold μ coeff x L * t / Real.sqrt n) ∧
      (1 / 8 : ℝ) * L * threshold μ coeff x L ≤
        coefficientLevy μ coeff (fun i => (Y i : ℝ)) (Real.sqrt n) := by
  obtain ⟨Y, hY⟩ := scaledVector_exists hμ hcoeff hn hL x 0
  refine ⟨Y, hY.close, ?_, hY.levy_ge⟩
  simpa only [mul_zero, sub_zero] using hY.smallBall

#print axioms scaledVector_exists
#print axioms zero_centered_scaledVector_exists

end
end RareZero.Rounding
