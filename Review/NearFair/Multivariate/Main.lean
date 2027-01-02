module

public import Review.NearFair.Multivariate.Coordinate

@[expose] public section

/-! # Multivariate small-ball bound from the proved Rogozin inequality -/

namespace NearFair.Multivariate

open Tikhomirov Finset Matrix

noncomputable section

theorem diffuse_box_le {d m : ℕ} {c t : ℝ} (hc : 0 < c)
    (U : Matrix (Fin (d + 1)) (Fin m) ℝ) (hU : LowerBound U c)
    (ht : t ≤ 2 * (c * (1 / 2 : ℝ) ^ (d + 1) / 48))
    (hsmall : ∀ l j, |U l j| ≤ c * (1 / 2 : ℝ) ^ (d + 1) / 48)
    {p : ℝ} (hp0 : 1 / 4 ≤ p) (hp1 : p ≤ 3 / 4) (z : Fin (d + 1) → ℝ) :
    prob (bernVec p (Fin m)) (BoxEvent U z t) ≤ (1 / 2 : ℝ) ^ (d + 1) := by
  let r : Fin (d + 1) := 0
  let R : ℝ := c * (1 / 2 : ℝ) ^ (d + 1) / 48
  have hR : 0 < R := by dsimp [R]; positivity
  have h := TailSmallBall.signLevy_mul_norm_le (by linarith : 0 < p)
    (by linarith : p < 1) (U r) hR ht (hsmall r)
  have hmin : (1 / 4 : ℝ) ≤ min p (1 - p) := le_min hp0 (by linarith)
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (min p (1 - p)) := by
    have hs := Real.sqrt_le_sqrt hmin
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
    exact hs
  have hrow := row_norm_ge hU r
  have hden := mul_le_mul hsqrt hrow hc.le (Real.sqrt_nonneg _)
  have hlev : 0 ≤ TailSmallBall.signLevy p (U r) t :=
    levy_nonneg (isLaw_bernVec (p := p) (by linarith) (by linarith) (Fin m)).nonneg _ _
  have hm := mul_le_mul_of_nonneg_left hden hlev
  have hbound : TailSmallBall.signLevy p (U r) t ≤ (1 / 2 : ℝ) ^ (d + 1) := by
    dsimp [R] at h
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (d + 1)]
  have hmono := prob_mono (isLaw_bernVec (p := p) (by linarith) (by linarith) (Fin m)).nonneg
    (fun v (hv : BoxEvent U z t v) => hv r)
  exact hmono.trans ((prob_le_levy _ _ _ (z r)).trans hbound)

/-- **Lemma 9.1**, uniform on `[1/4,3/4]`. The radius is chosen before
the ambient dimension, coefficient matrix, bias and center. -/
theorem multivariate_small_ball (d : ℕ) :
    ∀ c : ℝ, 0 < c → ∃ t : ℝ, 0 < t ∧
      ∀ m : ℕ, ∀ U : Matrix (Fin d) (Fin m) ℝ,
        (∀ l, l2norm (U l) ≤ 1) → LowerBound U c →
        ∀ p : ℝ, 1 / 4 ≤ p → p ≤ 3 / 4 → ∀ z : Fin d → ℝ,
          prob (bernVec p (Fin m)) (BoxEvent U z t) ≤ (max p (1 - p)) ^ d := by
  induction d with
  | zero =>
    intro c _
    refine ⟨1, by norm_num, ?_⟩
    intro m U _ _ p hp0 hp1 z
    simpa only [pow_zero] using
      (isLaw_bernVec (by linarith : 0 ≤ p) (by linarith : p ≤ 1) (Fin m)).prob_le_one (BoxEvent U z 1)
  | succ d ih =>
    intro c hc
    let κ : ℝ := c * (1 / 2 : ℝ) ^ (d + 1) / 48
    have hκ : 0 < κ := by dsimp [κ]; positivity
    have hc' : 0 < c / scaleFactor κ := div_pos hc (scaleFactor_pos hκ)
    obtain ⟨t₀, ht₀, hInd⟩ := ih (c / scaleFactor κ) hc'
    let t := min (κ / 2) t₀
    have ht : 0 < t := lt_min (by positivity) ht₀
    have htκ : t < κ := (min_le_left _ _).trans_lt (by linarith)
    have htt₀ : t ≤ t₀ := min_le_right _ _
    refine ⟨t, ht, ?_⟩
    intro m U hrow hU p hp0 hp1 z
    have hplaw := isLaw_bernVec (by linarith : 0 ≤ p) (by linarith : p ≤ 1) (Fin m)
    have hh : 0 ≤ max p (1 - p) := le_trans (by linarith : 0 ≤ p) (le_max_left _ _)
    by_cases hsmall : ∀ l j, |U l j| ≤ κ
    · have hdiff := diffuse_box_le hc U hU (show t ≤ 2 * κ by linarith) hsmall hp0 hp1 z
      have hhhalf : (1 / 2 : ℝ) ≤ max p (1 - p) := by
        have h1 := le_max_left p (1 - p)
        have h2 := le_max_right p (1 - p)
        linarith
      exact hdiff.trans (pow_le_pow_left₀ (by norm_num) hhhalf (d + 1))
    · push Not at hsmall
      obtain ⟨r, j, hpivot⟩ := hsmall
      have hpivot0 : U r j ≠ 0 := by
        intro hz
        rw [hz, abs_zero] at hpivot
        linarith
      let V := scaledElim κ r j U
      let z' : Fin d → ℝ := fun l => (z (r.succAbove l) - pivotRatio r j U l * z r) / scaleFactor κ
      let H := BoxEvent V z' t
      let G := fun v : Fin m → Bool => |TailSmallBall.signSum (U r) v - z r| ≤ t
      have hmono := prob_mono hplaw.nonneg (fun v (hv : BoxEvent U z t v) =>
        (show H v ∧ G v from ⟨boxEvent_scaledElim hκ r j U hrow hpivot.le z v hv, hv r⟩))
      have hupper : ∀ b, bern p b ≤ max p (1 - p) := by
        intro b
        cases b
        · exact le_max_right _ _
        · exact le_max_left _ _
      have hcond := prob_piW_and_le_of_unique_coordinate (fun _ : Fin m => bern p)
        (fun _ => isLaw_bern (by linarith) (by linarith)) j H G hh hupper
        (fun v a => boxEvent_update_zero V j (scaledElim_zero_pivot κ r j U hpivot0) z' t v a)
        (fun v a b ha hb => sign_interval_unique_update htκ (U r) j hpivot.le (z r) v a b ha hb)
      have hHle : prob (bernVec p (Fin m)) H ≤ (max p (1 - p)) ^ d := by
        have hmonoH := prob_mono hplaw.nonneg (fun v (hv : H v) l => (hv l).trans htt₀)
        exact hmonoH.trans (hInd m V (scaledElim_row_norm_le hκ r j U hrow hpivot.le)
          (scaledElim_lower hc.le hκ r j U hU) p hp0 hp1 z')
      calc prob (bernVec p (Fin m)) (BoxEvent U z t)
          ≤ max p (1 - p) * prob (bernVec p (Fin m)) H := hmono.trans hcond
        _ ≤ max p (1 - p) * (max p (1 - p)) ^ d := mul_le_mul_of_nonneg_left hHle hh
        _ = (max p (1 - p)) ^ (d + 1) := by rw [pow_succ]; ring

end

end NearFair.Multivariate
