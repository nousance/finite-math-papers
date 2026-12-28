module

public import Review.Tikhomirov.Rogozin.Main

@[expose] public section

/-!
# Tail small-ball bounds from the proved Bernoulli Rogozin inequality

The spread-out-tail step of the near-fair argument needs no additional
normal approximation input. Enlarging the Bernoulli radius until it dominates
every coefficient makes the truncated quadratic sum in Rogozin's inequality
equal to the full squared Euclidean norm. Translation and rescaling transfer
the estimate to signs, uniformly in the center of the interval.
-/

namespace NearFair.TailSmallBall

open Finset Tikhomirov

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def signSum (w : ι → ℝ) (v : ι → Bool) : ℝ :=
  ∑ i, (if v i then (1 : ℝ) else -1) * w i

def signLevy (p : ℝ) (w : ι → ℝ) (t : ℝ) : ℝ :=
  levy (bernVec p ι) (signSum w) t

omit [DecidableEq ι] in
theorem signSum_eq (w : ι → ℝ) (v : ι → Bool) :
    signSum w v = 2 * bsum w v - ∑ i, w i := by
  unfold signSum bsum
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases v i <;> simp [bit]
  ring

/-- A sign interval of radius `t` is a Bernoulli interval of radius `t/2`.
The concentration function already takes the supremum over every real center. -/
theorem signLevy_eq_bernLevy (p : ℝ) (w : ι → ℝ) (t : ℝ) :
    signLevy p w t = bernLevy p w (t / 2) := by
  have hf : signSum w = fun v => 2 * bsum w v + -(∑ i, w i) := by
    funext v
    rw [signSum_eq]
    ring
  rw [signLevy, hf, levy_add_const]
  have h := levy_const_mul (bernVec p ι) (bsum w) (c := 2) (by norm_num) (t / 2)
  norm_num at h
  simpa only [bernLevy, show (2 : ℝ) * (t / 2) = t by ring] using h

/-- Rogozin with an enlarged radius, without any normal approximation.
This form also covers the zero vector because it does not divide by its norm. -/
theorem signLevy_mul_norm_le {p R t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : ι → ℝ) (hR : 0 < R) (ht : t ≤ 2 * R) (hw : ∀ i, |w i| ≤ R) :
    signLevy p w t * (Real.sqrt (min p (1 - p)) * l2norm w) ≤ 12 * R := by
  have hq : 0 ≤ min p (1 - p) := le_min hp0.le (sub_nonneg.mpr hp1.le)
  have hs : (∑ i, min |w i| R ^ 2) = ∑ i, w i ^ 2 := by
    apply sum_congr rfl
    intro i _
    rw [min_eq_left (hw i), sq_abs]
  have h := Rogozin.bernLevy_mul_sqrt_le hp0 hp1 w hR
  rw [hs, Real.sqrt_mul hq] at h
  change bernLevy p w R * (Real.sqrt (min p (1 - p)) * l2norm w) ≤ 12 * R at h
  have hmono : signLevy p w t ≤ bernLevy p w R := by
    rw [signLevy_eq_bernLevy]
    exact bernLevy_mono hp0.le hp1.le w (by linarith)
  exact (mul_le_mul_of_nonneg_right hmono
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans h

/-- Divided form of the same bound for a nonzero tail. -/
theorem signLevy_le {p R t : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (w : ι → ℝ) (hR : 0 < R) (ht : t ≤ 2 * R) (hw : ∀ i, |w i| ≤ R)
    (hwn : 0 < l2norm w) :
    signLevy p w t ≤ 12 * R / (Real.sqrt (min p (1 - p)) * l2norm w) := by
  have hq : 0 < min p (1 - p) := lt_min hp0 (sub_pos.mpr hp1)
  exact (le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hq) hwn)).mpr
    (signLevy_mul_norm_le hp0 hp1 w hR ht hw)

/-- The constants of the class-II tail in the base near-fair proof.
The bias interval here is larger than the final theorem's window.
Only `κ > 0` is needed; a separate assumption `κ ≤ 1/4` is unnecessary. -/
theorem classII_tail_le_quarter {p K κ ν : ℝ}
    (hp0 : (99 : ℝ) / 200 ≤ p) (hp1 : p ≤ (101 : ℝ) / 200)
    (hK : 1 ≤ K) (hκ : 0 < κ) (hν : ν = κ / (4000 * K))
    (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 48 * K * ν)
    (hwn : κ - 2 * ν ≤ l2norm w) :
    signLevy p w (22 * K * ν) ≤ 1 / 4 := by
  have hK0 : 0 < K := by linarith
  have hν0 : 0 < ν := by rw [hν]; positivity
  have hKν : K * ν = κ / 4000 := by
    rw [hν]
    field_simp
  have hνsmall : ν ≤ κ / 4000 := by
    calc ν = 1 * ν := (one_mul _).symm
      _ ≤ K * ν := mul_le_mul_of_nonneg_right hK hν0.le
      _ = κ / 4000 := hKν
  have hwn0 : 0 < l2norm w := by linarith
  have hp0' : 0 < p := by linarith
  have hp1' : p < 1 := by linarith
  have hq : (99 : ℝ) / 200 ≤ min p (1 - p) := le_min hp0 (by linarith)
  have hsqrt : (7 : ℝ) / 10 ≤ Real.sqrt (min p (1 - p)) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hden : (7 : ℝ) / 10 * (κ - 2 * ν) ≤
      Real.sqrt (min p (1 - p)) * l2norm w :=
    mul_le_mul hsqrt hwn (by linarith) (Real.sqrt_nonneg _)
  have hR : 0 < 48 * K * ν := by positivity
  have ht : 22 * K * ν ≤ 2 * (48 * K * ν) := by nlinarith [mul_pos hK0 hν0]
  have hmain := signLevy_mul_norm_le hp0' hp1' w hR ht hw
  have hbudget : 12 * (48 * K * ν) ≤
      (1 / 4 : ℝ) * (Real.sqrt (min p (1 - p)) * l2norm w) := by
    nlinarith [hKν]
  have hden0 : 0 < Real.sqrt (min p (1 - p)) * l2norm w :=
    mul_pos (by linarith) hwn0
  exact (mul_le_mul_iff_left₀ hden0).mp (by
    nlinarith [hmain.trans hbudget])

/-- Every center has the same class-II tail bound, ready for conditioning
on the complementary coordinates of a row. -/
theorem classII_tail_prob_le_quarter {p K κ ν : ℝ}
    (hp0 : (99 : ℝ) / 200 ≤ p) (hp1 : p ≤ (101 : ℝ) / 200)
    (hK : 1 ≤ K) (hκ : 0 < κ) (hν : ν = κ / (4000 * K))
    (w : ι → ℝ) (hw : ∀ i, |w i| ≤ 48 * K * ν)
    (hwn : κ - 2 * ν ≤ l2norm w) (a : ℝ) :
    prob (bernVec p ι) (fun v => |signSum w v - a| ≤ 22 * K * ν) ≤ 1 / 4 :=
  (prob_le_levy (bernVec p ι) (signSum w) (22 * K * ν) a).trans
    (classII_tail_le_quarter hp0 hp1 hK hκ hν w hw hwn)

end

end NearFair.TailSmallBall
