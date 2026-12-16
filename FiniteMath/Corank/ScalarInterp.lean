module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A uniform bound on the aligned binary moment

Weighted AM–GM interpolates between exponents 1 and 1/2.  This yields
a bound independent of k which tends to 1 at zero and is at most 2^α.
-/

noncomputable section
namespace Scalar
open Filter Topology

/-- A continuous upper bound for the moment when all phases align. -/
def envelope (α s : ℝ) : ℝ := (Real.sqrt (1-s) + Real.sqrt s) ^ (2*α)

private lemma interpolate_one {x r T : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hr' : r ≤ 1) (hT : 0 ≤ T) :
    x ^ (1-r/2) / T ^ r ≤ (1-r)*x + r*(Real.sqrt x / T) := by
  have hw : 0 ≤ 1-r := by linarith
  refine le_trans (le_of_eq ?_) (Real.geom_mean_le_arith_mean2_weighted hw hr hx
    (div_nonneg (Real.sqrt_nonneg x) hT) (by ring))
  rw [Real.div_rpow (Real.sqrt_nonneg _) hT, ← mul_div_assoc, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hx, ← Real.rpow_add_of_nonneg hx hw (by positivity)]
  ring_nf

lemma interpolate {s r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1-s) ^ (1-r/2) + s ^ (1-r/2) ≤ (Real.sqrt (1-s) + Real.sqrt s) ^ r := by
  let T := Real.sqrt (1-s) + Real.sqrt s
  have h1 : 0 < 1 - s := by linarith
  have hT : 0 < T := add_pos_of_pos_of_nonneg (Real.sqrt_pos_of_pos h1) (Real.sqrt_nonneg _)
  have h := add_le_add (interpolate_one h1.le hr hr' hT.le) (interpolate_one hs hr hr' hT.le)
  rw [← add_div, add_add_add_comm, ← mul_add, ← mul_add, ← add_div, sub_add_cancel,
    show (Real.sqrt (1-s) + Real.sqrt s) / T = 1 from div_self hT.ne',
    mul_one, mul_one, sub_add_cancel] at h
  exact (div_le_one (Real.rpow_pos_of_pos hT r)).mp h

theorem aligned_moment {s α : ℝ} {k : ℕ} (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hk : 0 < (k : ℝ)) (hα : 0 ≤ α) (hr : α / k ≤ 1) :
    ((1-s) ^ (1-α/k/2) + s ^ (1-α/k/2)) ^ (2*k) ≤ envelope α s := by
  have h1 : 0 ≤ 1-s := by linarith
  refine (pow_le_pow_left₀ (by positivity)
    (interpolate hs hs' (div_nonneg hα hk.le) hr) (2*k)).trans_eq ?_
  unfold envelope
  rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  field_simp

lemma envelope_le {s α : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hα : 0 ≤ α) : envelope α s ≤ 2 ^ α := by
  have h1 : 0 ≤ 1-s := by linarith
  unfold envelope
  rw [Real.rpow_mul (by positivity), Real.rpow_two]
  apply Real.rpow_le_rpow (by positivity) _ hα
  nlinarith only [Real.sq_sqrt h1, Real.sq_sqrt hs, sq_nonneg (Real.sqrt (1-s) - Real.sqrt s)]

/-- For k s ≥ 1/1024, a fixed exponential saving on all but one phase
absorbs the full interpolation loss, uniformly in s. -/
theorem eventually_envelope {α q c : ℝ} (hα : 0 < α) (hq : 2 ^ α < q)
    (hq' : 1 < q) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 1/1024 ≤ k * s →
      envelope α s * (1 + (q-1) * Real.exp (-(c * (k*s)))) ≤ q := by
  let R := 1 + (q-1) * Real.exp (-(c * (1/1024)))
  have hR : R < q := by
    have h : Real.exp (-(c * (1/1024))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
    unfold R
    nlinarith only [mul_lt_mul_of_pos_left h (by linarith : 0 < q - 1)]
  have hcont : ContinuousAt (envelope α) 0 := by
    unfold envelope
    apply ContinuousAt.rpow_const _ (Or.inr (by positivity))
    fun_prop
  have near : ∀ᶠ s in 𝓝 (0:ℝ), envelope α s * R ≤ q :=
    (hcont.tendsto.mul_const R).eventually_le_const (by simpa [envelope] using hR)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp near
  have ht : Tendsto (fun k : ℕ => c * ((k : ℝ) * ε)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).2 ((tendsto_mul_const_atTop_of_pos hε).2
      tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun k : ℕ => 2 ^ α * (1 + (q-1) * Real.exp (-(c * (k * ε)))))
      atTop (𝓝 (2 ^ α)) := by
    simpa [Function.comp_def] using
      (((Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (q-1)).const_add 1).const_mul
        ((2 : ℝ) ^ α)
  filter_upwards [hlim.eventually_le_const hq] with k hk
  intro s hs hs' hks
  have hq1 : 0 ≤ q-1 := by linarith
  have he : 0 ≤ envelope α s := by unfold envelope; positivity
  by_cases h : s < ε
  · refine le_trans ?_ (hnear (y := s) (by simpa [Real.dist_eq, abs_of_nonneg hs] using h))
    unfold R
    gcongr
  · refine le_trans ?_ hk
    have hle : ε ≤ s := le_of_not_gt h
    gcongr
    exact envelope_le hs hs' hα.le

end Scalar
