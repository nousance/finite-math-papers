module

public import Review.BallsNormalProof.Stirling
public import Review.BallsNormalProof.Lattice
public import Review.BallsNormalProof.Counts

@[expose] public section

/-! Factorials near and far from their mean, with explicit errors. -/

noncomputable section
namespace BallsCell
open Finset BallsNormal

lemma stirling_rate {N : ℕ} (hN : 0 < N) : |Real.log (Stirling.stirlingSeq N) - Real.log (Real.sqrt Real.pi)| ≤ 1 / N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have low : Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq (k + 1)) :=
    Real.log_le_log hp (Stirling.sqrt_pi_le_stirlingSeq (Nat.succ_ne_zero k))
  have mono : Monotone fun j : ℕ => Real.log (Stirling.stirlingSeq (j + 1)) - 1 / ((j : ℝ) + 1) := by
    refine monotone_nat_of_le_succ fun j => ?_
    have h := Stirling.log_stirlingSeq_sdiff_le (j + 1)
    have : (1 : ℝ) / (12 * (j + 1 : ℕ) * ((j + 1 : ℕ) + 1)) ≤ 1 / ((j : ℝ) + 1) - 1 / (((j + 1 : ℕ) : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith [mul_nonneg this this]
    linarith
  have lim : Filter.Tendsto (fun j : ℕ => Real.log (Stirling.stirlingSeq (j + 1)) - 1 / ((j : ℝ) + 1)) Filter.atTop
      (nhds (Real.log (Real.sqrt Real.pi) - 0)) := by
    refine Filter.Tendsto.sub ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    exact ((Real.continuousAt_log hp.ne').tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi).comp (Filter.tendsto_add_atTop_nat 1)
  have up := mono.ge_of_tendsto lim k
  rw [abs_of_nonneg (by linarith)]
  push_cast; linarith

lemma factorial_near {a u : ℝ} {N : ℕ} (a0 : 0 < a) (hu : |u| ≤ a / 2) (hN : (N : ℝ) = a + u) :
      |Real.log N.factorial - model a u| ≤ 2 / a + 4 * |u| ^ 3 / a ^ 2 + |u| / a := by
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  have N0 : (0 : ℝ) < N := by rw [hN]; linarith
  have hS : |Real.log (Stirling.stirlingSeq N) - Real.log (Real.sqrt Real.pi)| ≤ 2 / a := by
    refine (stirling_rate (by exact_mod_cast N0)).trans ?_
    rw [div_le_div_iff₀ N0 a0, hN]; linarith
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


/-- The logarithm of the Poisson type weight a^N / N!. -/
def lw (a : ℝ) (N : ℕ) : ℝ := N * Real.log a - Real.log N.factorial

/-- Its value near the mean without the quadratic term. -/
def base (a : ℝ) : ℝ := a - Real.log (2 * Real.pi * a) / 2

lemma lw_near {a u : ℝ} {N : ℕ} (a0 : 0 < a) (hu : |u| ≤ a / 2) (hN : (N : ℝ) = a + u) :
    |lw a N - (base a - u ^ 2 / (2 * a))| ≤ 2 / a + 4 * |u| ^ 3 / a ^ 2 + |u| / a := by
  have h := factorial_near a0 hu hN
  have : lw a N - (base a - u ^ 2 / (2 * a)) = -(Real.log N.factorial - model a u) := by
    unfold lw base model; rw [hN]; ring
  rw [this, abs_neg]; exact h

lemma log_upper {v : ℝ} (hv : -1 < v) : v - (1 + v) * Real.log (1 + v) ≤ -(v ^ 2 / (4 * (1 + max v 0))) := by
  have p : 0 < 1 + v := by linarith
  have h := Real.log_le_sub_one_of_pos (x := (Real.sqrt (1 + v))⁻¹) (by positivity)
  have hs := Real.sq_sqrt p.le
  set t := Real.sqrt (1 + v) with ht
  have t0 : 0 < t := Real.sqrt_pos.2 p
  have e : Real.log (1 + v) = 2 * Real.log t := by rw [← hs, Real.log_pow]; norm_num
  rw [Real.log_inv] at h
  have h1 : Real.log t ≥ 1 - t⁻¹ := by linarith
  have hv2 : v = t ^ 2 - 1 := by linarith
  have h2 : v - (1 + v) * Real.log (1 + v) ≤ -(t - 1) ^ 2 := by
    rw [e]
    have : (1 + v) * (2 * Real.log t) ≥ t ^ 2 * (2 * (1 - t⁻¹)) := by
      rw [← hs]; gcongr
    have e2 : t ^ 2 * (2 * (1 - t⁻¹)) = 2 * t ^ 2 - 2 * t := by field_simp
    nlinarith
  refine h2.trans (neg_le_neg ?_)
  have m1 := le_max_left v 0
  have m2 := le_max_right v 0
  rw [div_le_iff₀ (by linarith)]
  have h3 : v ^ 2 = (t - 1) ^ 2 * (t + 1) ^ 2 := by rw [hv2]; ring
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith [sq_nonneg (t - 1)]

lemma lw_far {a S : ℝ} {N : ℕ} (a0 : 0 < a) (h1 : a ≤ S) (h2 : (N : ℝ) ≤ S) : lw a N ≤ a - ((N : ℝ) - a) ^ 2 / (4 * S) := by
  have S0 : 0 < S := a0.trans_le h1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : lw a 0 = 0 := by simp [lw]
    rw [this, sub_nonneg, div_le_iff₀ (by positivity)]
    push_cast; nlinarith
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := Stirling.le_log_factorial_stirling hN.ne'
  have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hp : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
  have h' : (N : ℝ) * Real.log N - N ≤ Real.log N.factorial := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = (N - a) / a := ⟨_, rfl⟩
  have eN : (N : ℝ) = a * (1 + v) := by rw [hv]; field_simp; ring
  have p1 : 0 < 1 + v := by by_contra h3; push Not at h3; nlinarith
  have l1 : Real.log N = Real.log a + Real.log (1 + v) := by rw [eN, Real.log_mul a0.ne' p1.ne']
  have h4 := mul_le_mul_of_nonneg_left (log_upper (v := v) (by linarith)) a0.le
  have h5 : lw a N ≤ a + a * (v - (1 + v) * Real.log (1 + v)) := by
    unfold lw; rw [l1] at h'
    have : (N : ℝ) * (Real.log a + Real.log (1 + v)) - N = N * Real.log a + a * ((1 + v) * Real.log (1 + v)) - a * (1 + v) := by
      rw [← eN]; conv_lhs => rw [mul_add]
      rw [← mul_assoc, ← eN]
    linarith
  have h6 : ((N : ℝ) - a) ^ 2 / (4 * S) ≤ a * (v ^ 2 / (4 * (1 + max v 0))) := by
    have e : ((N : ℝ) - a) ^ 2 = (a * v) ^ 2 := by rw [eN]; ring
    have m2 := le_max_right v 0
    have m3 : a * (1 + max v 0) ≤ S := by
      rcases max_cases v 0 with h | h
      · rw [h.1, ← eN]; exact h2
      · rw [h.1]; linarith
    rw [e, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left m3 (by positivity : 0 ≤ 4 * (a * v ^ 2))
    nlinarith
  linarith

end BallsCell
