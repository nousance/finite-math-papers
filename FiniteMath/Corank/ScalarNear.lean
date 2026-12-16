module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Small masses in the binary scalar restriction estimate

If k s ≤ 1/1024, then the square of the smaller amplitude costs at most
s / (16 k), uniformly for large k.  The diagonal part of the squared
norm contracts by at least s / 2.  Bounding the exponential of the
cross term by a quadratic leaves a linear term which vanishes on summation.
The phases can be any family of unit complex numbers summing to zero.
-/

noncomputable section
namespace Scalar
open Filter Topology
open scoped ComplexConjugate

private lemma exp_quadratic {x : ℝ} (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x^2 := by
  have h : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg, ← one_div] at h
  have h' := (le_div_iff₀ (Real.exp_pos x)).mp h
  apply le_of_mul_le_mul_left _ (show 0 < 1 - x by linarith)
  have hq := mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)
  exact h'.trans (by nlinarith only [hq])

private lemma small_square {k s r : ℝ}
    (hk : 0 < k) (hs : 0 ≤ s) (hr : r ≤ 1 / 2)
    (hr' : k ^ r ≤ 2) (hks : k * s ≤ 1 / 1024) :
    k * (s ^ (1 - r/2)) ^ 2 ≤ s / 16 := by
  have hk' : 0 ≤ k * s := by positivity
  have hr1 : 0 ≤ 1 - r := by linarith
  have hb : (k * s) ^ (1 - r) ≤ 1 / 32 := by
    refine (Real.rpow_le_rpow_of_exponent_ge' hk' (by linarith) (by norm_num :
      (0 : ℝ) ≤ 1/2) (by linarith : 1/2 ≤ 1-r)).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  calc
    k * (s ^ (1 - r/2)) ^ 2 = k ^ r * (k * s) ^ (1 - r) * s := by
      rw [Real.mul_rpow hk.le hs, ← mul_assoc, ← Real.rpow_add hk, add_sub_cancel,
        Real.rpow_one, mul_assoc, ← Real.rpow_add_one' hs (by linarith : 1-r+1 ≠ 0),
        ← Real.rpow_two, ← Real.rpow_mul hs]
      ring_nf
    _ ≤ 2 * (1/32) * s := by gcongr
    _ = s / 16 := by ring

private lemma small_exp_bound {k s x : ℝ} (hk : 0 ≤ k)
    (hks : k * s ≤ 1 / 1024) (hx : k * x ^ 2 ≤ s / 16) :
    Real.exp (2 * k * x) ≤ Real.exp (k * s / 2) + 2 * k * x := by
  have hsq : (2 * k * x)^2 ≤ k * s / 4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hx hk]
  have hle : 2 * k * x ≤ 1 / 2 := by
    nlinarith only [hsq, hks, sq_nonneg (2 * k * x - 1/2)]
  exact (exp_quadratic hle).trans (by linarith [Real.add_one_le_exp (k * s / 2)])

lemma norm_square {z : ℂ} (hz : ‖z‖ = 1) (a b : ℂ) :
    ‖a + z * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (z * b * conj a).re := by
  rw [add_comm a, Complex.sq_norm, Complex.normSq_add,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, hz, one_mul, add_comm (‖b‖^2)]

private lemma small_term {s : ℝ} {k : ℕ} {a b z : ℂ} (hz : ‖z‖ = 1)
    (hk : 1 ≤ (k : ℝ)) (hks : k * s ≤ 1 / 1024) (hs : 0 ≤ s)
    (ha : ‖a‖ ^ 2 ≤ 1 - s) (hb : k * ‖b‖ ^ 2 ≤ s / 16) :
    Real.exp (k * s / 2) * ‖a + z * b‖ ^ (2*k) ≤
      Real.exp (k * s / 2) + 2 * k * (z * b * conj a).re := by
  have hka : (0 : ℝ) ≤ k := by positivity
  have ha' : ‖a‖ ≤ 1 := by nlinarith
  have hb' : ‖b‖ ^ 2 ≤ s / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg ‖b‖)]
  have hcross : |(z * b * conj a).re| ≤ ‖b‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, hz, one_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg b) ha'
  have hx : (k : ℝ) * (z * b * conj a).re ^ 2 ≤ s / 16 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hka) hb
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcross 2
  rw [pow_mul]
  calc
    _ ≤ Real.exp (k * s / 2) * Real.exp (‖a + z * b‖ ^ 2 - 1) ^ k := by
      gcongr
      linarith [Real.add_one_le_exp (‖a + z * b‖ ^ 2 - 1)]
    _ ≤ Real.exp (2 * k * (z * b * conj a).re) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp, norm_square hz]
      linarith only [mul_le_mul_of_nonneg_left ha hka, mul_le_mul_of_nonneg_left hb' hka]
    _ ≤ _ := small_exp_bound hka hks hx

/-- Uniform small-mass estimate including the endpoint s = 0. -/
theorem small_mass {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (hzsum : ∑ i, z i = 0)
    {s r : ℝ} {k : ℕ} (hk : 1 ≤ (k : ℝ))
    (hr : r ≤ 1 / 2) (hr' : (k : ℝ) ^ r ≤ 2)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hks : k * s ≤ 1 / 1024)
    {a b : ℂ} (ha : ‖a‖ ≤ (1-s) ^ (1-r/2)) (hb : ‖b‖ ≤ s ^ (1-r/2)) :
    ∑ i, ‖a + z i * b‖ ^ (2*k) ≤ (Fintype.card ι : ℝ) := by
  have ha' : ‖a‖ ^ 2 ≤ 1 - s := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans ?_
    rw [← Real.rpow_two, ← Real.rpow_mul (by linarith : 0 ≤ 1-s)]
    exact Real.rpow_le_self_of_le_one (by linarith) (by linarith) (by linarith)
  have hb' : (k : ℝ) * ‖b‖ ^ 2 ≤ s / 16 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2)
      (by positivity)) (small_square (by linarith) hs hr hr' hks)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (k * s / 2))
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => small_term (hz i) hk hks hs ha' hb')).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, ← Finset.sum_mul, hzsum]
  simp [mul_comm]

/-- The only large-k bound on variable powers used near zero. -/
theorem eventually_exponent (α : ℝ) :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (α / k) ≤ 2 := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) ^ (α/k)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (tendsto_rpow_div_mul_add α 1 0 zero_ne_one).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  exact h.eventually_le_const (by norm_num)

end Scalar
