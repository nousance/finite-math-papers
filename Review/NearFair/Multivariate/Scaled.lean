module

public import Review.NearFair.Multivariate.Elimination

@[expose] public section

namespace NearFair.Multivariate

open Tikhomirov Finset Matrix

noncomputable section

def scaleFactor (κ : ℝ) : ℝ := 1 + 1 / κ

def scaledElim {d m : ℕ} (κ : ℝ) (r : Fin (d + 1)) (j : Fin m)
    (U : Matrix (Fin (d + 1)) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  (scaleFactor κ)⁻¹ • elimRows r j U

theorem scaleFactor_pos {κ : ℝ} (hκ : 0 < κ) : 0 < scaleFactor κ := by
  unfold scaleFactor
  positivity

theorem scaledElim_row_norm_le {d m : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (r : Fin (d + 1)) (j : Fin m) (U : Matrix (Fin (d + 1)) (Fin m) ℝ)
    (hrow : ∀ l, l2norm (U l) ≤ 1) (hpivot : κ ≤ |U r j|) (l : Fin d) :
    l2norm (scaledElim κ r j U l) ≤ 1 := by
  change l2norm ((scaleFactor κ)⁻¹ • elimRows r j U l) ≤ 1
  rw [Tikhomirov.Compressible.l2norm_smul, abs_of_pos (inv_pos.mpr (scaleFactor_pos hκ))]
  have h := mul_le_mul_of_nonneg_left (elimRows_norm_le hκ r j U hrow hpivot l)
    (inv_nonneg.mpr (scaleFactor_pos hκ).le)
  exact h.trans_eq (inv_mul_cancel₀ (scaleFactor_pos hκ).ne')

theorem scaledElim_lower {d m : ℕ} {c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 < κ)
    (r : Fin (d + 1)) (j : Fin m) (U : Matrix (Fin (d + 1)) (Fin m) ℝ)
    (hU : LowerBound U c) : LowerBound (scaledElim κ r j U) (c / scaleFactor κ) := by
  intro w
  have he : (scaledElim κ r j U).transpose *ᵥ w =
      (scaleFactor κ)⁻¹ • ((elimRows r j U).transpose *ᵥ w) := by
    rw [scaledElim, transpose_smul, smul_mulVec]
  rw [he, Tikhomirov.Compressible.l2norm_smul,
    abs_of_pos (inv_pos.mpr (scaleFactor_pos hκ))]
  have h := mul_le_mul_of_nonneg_left (elimRows_lower hc r j U hU w)
    (inv_nonneg.mpr (scaleFactor_pos hκ).le)
  convert h using 1; ring

theorem scaledElim_zero_pivot {d m : ℕ} (κ : ℝ) (r : Fin (d + 1)) (j : Fin m)
    (U : Matrix (Fin (d + 1)) (Fin m) ℝ) (hpivot : U r j ≠ 0) (l : Fin d) :
    scaledElim κ r j U l j = 0 := by
  change (scaleFactor κ)⁻¹ * elimRows r j U l j = 0
  rw [elimRows_zero_pivot r j U hpivot l, mul_zero]

theorem signSum_scaledElim {d m : ℕ} (κ : ℝ) (r : Fin (d + 1)) (j : Fin m)
    (U : Matrix (Fin (d + 1)) (Fin m) ℝ) (l : Fin d) (v : Fin m → Bool) :
    TailSmallBall.signSum (scaledElim κ r j U l) v =
      (TailSmallBall.signSum (U (r.succAbove l)) v -
        pivotRatio r j U l * TailSmallBall.signSum (U r) v) / scaleFactor κ := by
  unfold TailSmallBall.signSum
  rw [mul_sum, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro t _
  change (if v t then (1 : ℝ) else -1) *
      ((scaleFactor κ)⁻¹ * (U (r.succAbove l) t - pivotRatio r j U l * U r t)) = _
  ring

theorem boxEvent_scaledElim {d m : ℕ} {κ t : ℝ} (hκ : 0 < κ)
    (r : Fin (d + 1)) (j : Fin m) (U : Matrix (Fin (d + 1)) (Fin m) ℝ)
    (hrow : ∀ l, l2norm (U l) ≤ 1) (hpivot : κ ≤ |U r j|)
    (z : Fin (d + 1) → ℝ) (v : Fin m → Bool) (hv : BoxEvent U z t v) :
    BoxEvent (scaledElim κ r j U)
      (fun l => (z (r.succAbove l) - pivotRatio r j U l * z r) / scaleFactor κ) t v := by
  intro l
  rw [signSum_scaledElim, ← sub_div, abs_div, abs_of_pos (scaleFactor_pos hκ)]
  apply (div_le_iff₀ (scaleFactor_pos hκ)).2
  have he : TailSmallBall.signSum (U (r.succAbove l)) v -
      pivotRatio r j U l * TailSmallBall.signSum (U r) v -
      (z (r.succAbove l) - pivotRatio r j U l * z r) =
      (TailSmallBall.signSum (U (r.succAbove l)) v - z (r.succAbove l)) -
      pivotRatio r j U l * (TailSmallBall.signSum (U r) v - z r) := by ring
  rw [he]
  have hm : |pivotRatio r j U l| * |TailSmallBall.signSum (U r) v - z r| ≤ 1 / κ * t :=
    mul_le_mul (pivotRatio_le hκ r j U hrow hpivot l) (hv r) (abs_nonneg _) (by positivity)
  have hsecond : |pivotRatio r j U l * (TailSmallBall.signSum (U r) v - z r)| ≤ 1 / κ * t := by
    rw [abs_mul]
    exact hm
  have h := (abs_sub (TailSmallBall.signSum (U (r.succAbove l)) v - z (r.succAbove l))
    (pivotRatio r j U l * (TailSmallBall.signSum (U r) v - z r))).trans
      (add_le_add (hv (r.succAbove l)) hsecond)
  exact h.trans_eq (by unfold scaleFactor; ring)

end

end NearFair.Multivariate
