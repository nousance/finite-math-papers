module

public import Review.NearFair.Multivariate.Scaled
public import Review.NearFair.Fiber

@[expose] public section

namespace NearFair.Multivariate

open Tikhomirov Finset Matrix

noncomputable section

theorem signSum_update_zero {m : ℕ} (u : Fin m → ℝ) (j : Fin m) (hj : u j = 0)
    (v : Fin m → Bool) (a : Bool) :
    TailSmallBall.signSum u (Function.update v j a) = TailSmallBall.signSum u v := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp [hj]
  · rw [Function.update_of_ne hi]

theorem boxEvent_update_zero {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℝ)
    (j : Fin m) (hj : ∀ l, U l j = 0) (z : Fin d → ℝ) (t : ℝ)
    (v : Fin m → Bool) (a : Bool) :
    BoxEvent U z t (Function.update v j a) ↔ BoxEvent U z t v := by
  simp only [BoxEvent, signSum_update_zero _ j (hj _)]

theorem signSum_update_diff {m : ℕ} (u : Fin m → ℝ) (j : Fin m)
    (v : Fin m → Bool) (a b : Bool) :
    TailSmallBall.signSum u (Function.update v j a) - TailSmallBall.signSum u (Function.update v j b) =
      ((if a then (1 : ℝ) else -1) - (if b then (1 : ℝ) else -1)) * u j := by
  unfold TailSmallBall.signSum
  rw [← sum_sub_distrib, sum_eq_single j]
  · simp only [Function.update_self]
    ring
  · intro i _ hi
    rw [Function.update_of_ne hi, Function.update_of_ne hi, sub_self]
  · simp

theorem sign_interval_unique_update {m : ℕ} {κ t : ℝ} (ht : t < κ)
    (u : Fin m → ℝ) (j : Fin m) (hj : κ ≤ |u j|) (z : ℝ)
    (v : Fin m → Bool) (a b : Bool)
    (ha : |TailSmallBall.signSum u (Function.update v j a) - z| ≤ t)
    (hb : |TailSmallBall.signSum u (Function.update v j b) - z| ≤ t) : a = b := by
  have h := abs_sub_le (TailSmallBall.signSum u (Function.update v j a)) z
    (TailSmallBall.signSum u (Function.update v j b))
  rw [abs_sub_comm z] at h
  rw [signSum_update_diff] at h
  cases a <;> cases b <;> try rfl
  all_goals
    norm_num [abs_mul, abs_neg] at h
    exfalso
    linarith

end

end NearFair.Multivariate
