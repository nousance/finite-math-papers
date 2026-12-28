module

public import Review.Tikhomirov.Rounding.ThresholdBound
public import Review.Tikhomirov.Rogozin.Main
public import Review.NearFair.TailSmallBall

@[expose] public section

/-!
# Uniform threshold and atom bounds

The same threshold constant works for every `p` in `[1/4,1/2]`.
The proof invokes the completed Bernoulli Rogozin theorem, and the atom
bound uses the actual finite sign-vector law.
-/

namespace NearFair

open Tikhomirov

noncomputable section

def uniformThresholdConstant (δ ν : ℝ) : ℝ :=
  max 1 (12 / (ν * Real.sqrt (δ / 4)))

theorem uniformThresholdConstant_ge_one (δ ν : ℝ) :
    1 ≤ uniformThresholdConstant δ ν := le_max_left _ _

/-- The incompressible threshold bound, uniform in the bias. -/
theorem threshold_le_uniform {p δ ν L : ℝ} {n : ℕ}
    (hp0 : 1 / 4 ≤ p) (hp1 : p ≤ 1 / 2) (hδ : 0 < δ) (hν : 0 < ν)
    (hL : uniformThresholdConstant δ ν ≤ L)
    {x : Fin n → ℝ} (hx : x ∈ Incomp n δ ν) :
    threshold p x L ≤ ν / Real.sqrt n := by
  have hden : 0 < ν * Real.sqrt (δ / 4) := by positivity
  have hprod : δ / 4 ≤ p * δ := by nlinarith
  have hdenle : ν * Real.sqrt (δ / 4) ≤ ν * Real.sqrt (p * δ) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) hν.le
  have hfrac : 12 / (ν * Real.sqrt (p * δ)) ≤ 12 / (ν * Real.sqrt (δ / 4)) := by
    exact div_le_div_of_nonneg_left (by norm_num) hden hdenle
  apply Rounding.threshold_le_of_incomp
    (C := 12)
    (fun p _m a R hp0 hp1 hR => Rogozin.bernLevy_mul_sqrt_le hp0 hp1 a hR)
    (by linarith) hp1 hδ hν hx
  apply max_le
  · exact (uniformThresholdConstant_ge_one δ ν).trans hL
  · exact hfrac.trans ((le_max_right _ _).trans hL)

/-- Every atom of a sign sum is bounded by the threshold budget.
This includes equality at the threshold; no limiting assertion is assumed. -/
theorem sign_atom_le_of_threshold_le {p L t : ℝ} {n : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : 1 ≤ L)
    (x : Fin n → ℝ) (ht : threshold p x L ≤ t) (a : ℝ) :
    prob (bernVec p (Fin n)) (fun b => TailSmallBall.signSum x b = a) ≤ L * t := by
  have ht0 : 0 ≤ t := (threshold_nonneg p x L).trans ht
  have hpoint : prob (bernVec p (Fin n)) (fun b => TailSmallBall.signSum x b = a) ≤
      TailSmallBall.signLevy p x 0 := by
    have h := prob_le_levy (bernVec p (Fin n)) (TailSmallBall.signSum x) 0 a
    exact (prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg
      (fun b hb => by rw [hb, sub_self, abs_zero])).trans h
  have hzero : TailSmallBall.signLevy p x 0 = bernLevy p x 0 := by
    rw [TailSmallBall.signLevy_eq_bernLevy, zero_div]
  rw [hzero] at hpoint
  exact hpoint.trans ((bernLevy_mono hp0 hp1 x ht0).trans
    (bernLevy_le_of_threshold_le hp0 hp1 hL x ht))

end

end NearFair
