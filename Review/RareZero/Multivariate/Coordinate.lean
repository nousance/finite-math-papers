module

public import Review.RareZero.Mask.Basic
public import Review.NearFair.Multivariate.Scaled
public import Review.NearFair.Fiber

@[expose] public section

/-!
# Ternary coordinate separation and elimination

The deterministic elimination matrices are the existing checked ones.
Only the event and the coordinate values change. Distinct ternary values
are separated by at least one, so an interval of radius strictly below
half the pivot size admits at most one value of the pivot coordinate.
-/

namespace RareZero.Multivariate

open Tikhomirov Finset Matrix
open NearFair.Multivariate

noncomputable section

abbrev LowerBound {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ) (c : ℝ) : Prop :=
  NearFair.Multivariate.LowerBound U c

def BoxEvent {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ) (z : Fin d → ℝ)
    (t : ℝ) (v : Fin m → Option Bool) : Prop :=
  ∀ l, |ternarySum (U l) v - z l| ≤ t

theorem ternaryValue_separated (a b : Option Bool) (hab : a ≠ b) :
    1 ≤ |ternaryValue a - ternaryValue b| := by
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (hab rfl)
    | some b => cases b <;> norm_num
  | some a =>
    cases b with
    | none => cases a <;> norm_num
    | some b => cases a <;> cases b <;> norm_num at *

theorem ternarySum_update_zero {m : ℕ} (u : Fin m → ℝ) (j : Fin m) (hj : u j = 0)
    (v : Fin m → Option Bool) (a : Option Bool) :
    ternarySum u (Function.update v j a) = ternarySum u v := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp [hj]
  · rw [Function.update_of_ne hi]

theorem boxEvent_update_zero {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ)
    (j : Fin m) (hj : ∀ l, U l j = 0) (z : Fin d → ℝ) (t : ℝ)
    (v : Fin m → Option Bool) (a : Option Bool) :
    BoxEvent U z t (Function.update v j a) ↔ BoxEvent U z t v := by
  simp only [BoxEvent, ternarySum_update_zero _ j (hj _)]

theorem ternarySum_update_diff {m : ℕ} (u : Fin m → ℝ) (j : Fin m)
    (v : Fin m → Option Bool) (a b : Option Bool) :
    ternarySum u (Function.update v j a) - ternarySum u (Function.update v j b) =
      (ternaryValue a - ternaryValue b) * u j := by
  unfold ternarySum
  rw [← sum_sub_distrib, sum_eq_single j]
  · simp only [Function.update_self]
    ring
  · intro i _ hi
    rw [Function.update_of_ne hi, Function.update_of_ne hi, sub_self]
  · simp

theorem ternary_interval_unique_update {m : ℕ} {κ t : ℝ} (ht : 2 * t < κ)
    (u : Fin m → ℝ) (j : Fin m) (hj : κ ≤ |u j|) (z : ℝ)
    (v : Fin m → Option Bool) (a b : Option Bool)
    (ha : |ternarySum u (Function.update v j a) - z| ≤ t)
    (hb : |ternarySum u (Function.update v j b) - z| ≤ t) : a = b := by
  by_contra hab
  have hsep := ternaryValue_separated a b hab
  have h := abs_sub_le (ternarySum u (Function.update v j a)) z
    (ternarySum u (Function.update v j b))
  rw [abs_sub_comm z, ternarySum_update_diff, abs_mul] at h
  have hlarge := mul_le_mul_of_nonneg_right hsep (abs_nonneg (u j))
  nlinarith

theorem ternarySum_scaledElim {d m : ℕ} (κ : ℝ) (r : Fin (d + 1)) (j : Fin m)
    (U : Matrix (Fin (d + 1)) (Fin m) ℝ) (l : Fin d) (v : Fin m → Option Bool) :
    ternarySum (scaledElim κ r j U l) v =
      (ternarySum (U (r.succAbove l)) v -
        pivotRatio r j U l * ternarySum (U r) v) / scaleFactor κ := by
  unfold ternarySum
  rw [mul_sum, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  change ternaryValue (v i) *
      ((scaleFactor κ)⁻¹ * (U (r.succAbove l) i - pivotRatio r j U l * U r i)) = _
  ring

theorem boxEvent_scaledElim {d m : ℕ} {κ t : ℝ} (hκ : 0 < κ)
    (r : Fin (d + 1)) (j : Fin m) (U : Matrix (Fin (d + 1)) (Fin m) ℝ)
    (hrow : ∀ l, l2norm (U l) ≤ 1) (hpivot : κ ≤ |U r j|)
    (z : Fin (d + 1) → ℝ) (v : Fin m → Option Bool) (hv : BoxEvent U z t v) :
    BoxEvent (scaledElim κ r j U)
      (fun l => (z (r.succAbove l) - pivotRatio r j U l * z r) / scaleFactor κ) t v := by
  intro l
  rw [ternarySum_scaledElim, ← sub_div, abs_div, abs_of_pos (scaleFactor_pos hκ)]
  apply (div_le_iff₀ (scaleFactor_pos hκ)).2
  have he : ternarySum (U (r.succAbove l)) v -
      pivotRatio r j U l * ternarySum (U r) v -
      (z (r.succAbove l) - pivotRatio r j U l * z r) =
      (ternarySum (U (r.succAbove l)) v - z (r.succAbove l)) -
      pivotRatio r j U l * (ternarySum (U r) v - z r) := by ring
  rw [he]
  have hm : |pivotRatio r j U l| * |ternarySum (U r) v - z r| ≤ 1 / κ * t :=
    mul_le_mul (pivotRatio_le hκ r j U hrow hpivot l) (hv r) (abs_nonneg _) (by positivity)
  have hsecond : |pivotRatio r j U l * (ternarySum (U r) v - z r)| ≤ 1 / κ * t := by
    rw [abs_mul]
    exact hm
  have h := (abs_sub (ternarySum (U (r.succAbove l)) v - z (r.succAbove l))
    (pivotRatio r j U l * (ternarySum (U r) v - z r))).trans
      (add_le_add (hv (r.succAbove l)) hsecond)
  exact h.trans_eq (by unfold scaleFactor; ring)

end

end RareZero.Multivariate
