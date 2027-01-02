module

public import Review.BallsNormalProof.Fourier
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Factorials near their mean -/

noncomputable section
namespace BallsNormal
open Finset

/-- The logarithm of a factorial near a, up to terms that vanish. -/
def model (a u : ℝ) : ℝ := (a + u) * Real.log a - a + Real.log (2 * Real.pi * a) / 2 + u ^ 2 / (2 * a)

lemma log_near {v : ℝ} (h : |v| ≤ 1 / 2) : |Real.log (1 + v) - (v - v ^ 2 / 2)| ≤ 2 * |v| ^ 3 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -v) (by rw [abs_neg]; linarith) 2
  rw [abs_neg] at h1
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_one, Nat.cast_zero, Nat.cast_one, div_one] at h1
  have e : -v + (-v) ^ (1 + 1) / (1 + 1) + Real.log (1 - -v) = Real.log (1 + v) - (v - v ^ 2 / 2) := by
    rw [sub_neg_eq_add]; ring
  rw [e] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h2 := mul_nonneg (by positivity : 0 ≤ |v| ^ 3) (by linarith : 0 ≤ 1 - 2 * |v|)
  linarith [h2, (by ring : |v| ^ (2 + 1) = |v| ^ 3), (by ring : 2 * |v| ^ 3 * (1 - |v|) = |v| ^ 3 + |v| ^ 3 * (1 - 2 * |v|))]

lemma stirling_log {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |Real.log (Stirling.stirlingSeq N) - Real.log (Real.sqrt Real.pi)| ≤ ε := by
  have h := (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  obtain ⟨N₀, h0⟩ := Metric.tendsto_atTop.1 h ε hε
  exact ⟨N₀, fun N hN => by simpa [Real.dist_eq] using (h0 N hN).le⟩

/-- The error of the model. -/
lemma factorial_model {ε : ℝ} (hε : 0 < ε) : ∃ a₀ : ℝ, ∀ (a u : ℝ) (N : ℕ), a₀ ≤ a → 0 < a →
    |u| ≤ a / 2 → (N : ℝ) = a + u →
      |Real.log N.factorial - model a u| ≤ ε + 4 * |u| ^ 3 / a ^ 2 + |u| / a := by
  obtain ⟨N₀, h0⟩ := stirling_log hε
  refine ⟨2 * N₀ + 1, fun a u N ha a0 hu hN => ?_⟩
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have N0 : (0 : ℝ) < N := by rw [hN]; linarith
  have hNN : N₀ ≤ N := by exact_mod_cast (by rw [hN]; linarith : (N₀ : ℝ) ≤ N)
  have hS := h0 N hNN
  have hf := Stirling.log_stirlingSeq_formula N
  set v := u / a with hv
  have huv : u = a * v := by rw [hv]; field_simp
  have v1 : |v| ≤ 1 / 2 := by rw [hv, abs_div, abs_of_pos a0, div_le_iff₀ a0]; linarith
  have v2 := abs_le.1 v1
  have hl := log_near v1
  have eN : (N : ℝ) = a * (1 + v) := by rw [hN, huv]; ring
  have p1 : 0 < 1 + v := by linarith
  have l1 : Real.log N = Real.log a + Real.log (1 + v) := by rw [eN, Real.log_mul a0.ne' p1.ne']
  have l2 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log a + Real.log (1 + v) := by
    rw [Real.log_mul two_ne_zero N0.ne', l1]; ring
  have l3 : Real.log ((N : ℝ) / Real.exp 1) = Real.log a + Real.log (1 + v) - 1 := by
    rw [Real.log_div N0.ne' (Real.exp_pos 1).ne', l1, Real.log_exp]
  have l4 : Real.log (2 * Real.pi * a) = Real.log 2 + Real.log Real.pi + Real.log a := by
    rw [Real.log_mul (by positivity) a0.ne', Real.log_mul two_ne_zero Real.pi_pos.ne']
  have l5 : Real.log (Real.sqrt Real.pi) = Real.log Real.pi / 2 := Real.log_sqrt Real.pi_pos.le
  rw [l2, l3] at hf
  set L := Real.log (1 + v) with hL
  have key : Real.log N.factorial - model a u = (Real.log (Stirling.stirlingSeq N) - Real.log (Real.sqrt Real.pi)) +
      a * (1 + v) * (L - (v - v ^ 2 / 2)) - a * v ^ 3 / 2 + L / 2 := by
    rw [hf, l5, model, l4, eN, huv]
    field_simp
    ring
  rw [key]
  have b1 : |a * (1 + v) * (L - (v - v ^ 2 / 2))| ≤ 3 * (a * |v| ^ 3) := by
    rw [abs_mul, abs_of_pos (mul_pos a0 p1)]
    have : a * (1 + v) ≤ a * (3 / 2) := by gcongr; linarith
    calc _ ≤ a * (3 / 2) * (2 * |v| ^ 3) := mul_le_mul this hl (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have b2 : |a * v ^ 3 / 2| ≤ a * |v| ^ 3 := by
    rw [abs_div, abs_mul, abs_of_pos a0, abs_pow, abs_two]
    have : 0 ≤ a * |v| ^ 3 := by positivity
    linarith
  have b3 : |L / 2| ≤ |v| := by
    have h3 : |v| ^ 3 ≤ |v| / 4 := by
      have : |v| ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
      nlinarith [abs_nonneg v]
    have h4 : |v - v ^ 2 / 2| ≤ 5 / 4 * |v| := by
      have : v - v ^ 2 / 2 = v * (1 - v / 2) := by ring
      rw [this, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> linarith
    have h5 : |L| ≤ |L - (v - v ^ 2 / 2)| + |v - v ^ 2 / 2| := by
      have := abs_add_le (L - (v - v ^ 2 / 2)) (v - v ^ 2 / 2); rwa [sub_add_cancel] at this
    rw [abs_div, abs_two]; linarith [abs_nonneg v]
  have e1 : 4 * |u| ^ 3 / a ^ 2 = 4 * (a * |v| ^ 3) := by
    rw [huv, abs_mul, abs_of_pos a0]; field_simp
  have e2 : |u| / a = |v| := by rw [huv, abs_mul, abs_of_pos a0]; field_simp
  rw [e1, e2]
  rw [abs_le] at *
  constructor <;> linarith [hS.1, hS.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

end BallsNormal
