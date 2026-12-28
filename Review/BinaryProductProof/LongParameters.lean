module

public import Review.BinaryProductProof.LongRange

@[expose] public section

/-! # The two endpoint products and the descent in length

Before the crossover the coefficient of the power of two settles the
comparison. At the last required length the other endpoint is strictly
larger. Convexity then bounds all the remaining lengths.
-/

namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

variable {h t : ℕ}

theorem last_range (size : 5 ≤ h) : 2 ≤ last h ∧ last h+2 ≤ h := by
  unfold last
  omega

private lemma power_bound {u : ℕ} (lo : 3 ≤ u) : 3*u+10 < 2^(u+2) := by
  induction u, lo using Nat.le_induction with
  | base => decide
  | succ u _ ih =>
    rw [show u+1+2 = u+2+1 by omega, pow_succ]
    omega

lemma last_below (size : 5 ≤ h) :
    (2*h-last h)*(H h+2^(last h)) < (h+2)*3*2^(h-2) := by
  by_cases big : 10 ≤ h
  · have range : 3 ≤ last h ∧ 2*last h+4 ≤ h ∧ h ≤ 2*last h+5 := by
      unfold last
      omega
    have coeff : 2*h-last h < 2^(last h+2) :=
      lt_of_le_of_lt (by omega : 2*h-last h ≤ 3*last h+10) (power_bound range.1)
    have extra : (2*h-last h)*2^(last h) < 2^(h-2) := by
      have bound := Nat.mul_lt_mul_of_pos_right coeff (show 0 < 2^(last h) by positivity)
      rw [← pow_add] at bound
      exact bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have main : 2*(2*h-last h)+1 ≤ (h+2)*3 := by omega
    rw [show H h = 2^(h-2)*2 from pow_step (by omega : 1 ≤ h-1)]
    nlinarith only [extra, Nat.mul_le_mul_right (2^(h-2)) main]
  · interval_cases h <;> decide

private lemma plateau (size : 5 ≤ h) (start : last h ≤ t) (room : t+2 ≤ h) :
    limit h t = (h+2)*3*2^(h-2) := by
  have bound := Boundary.endpoints (t:=last h) (b:=2*h-t) size (by omega) (by omega)
  rw [Boundary.lower_end size] at bound
  unfold Boundary.value at bound
  rw [show 2*h-(2*h-t) = t by omega, show 2*h-(2*h-last h) = last h by omega,
    max_eq_left (last_below size).le] at bound
  exact max_eq_left bound

theorem crossing (size : 5 ≤ h) (pos : 1 ≤ t) (room : t+2 ≤ h) :
    limit h t = if 2*t+6 ≤ h then (2*h-t)*(H h+2^t) else (h+2)*3*2^(h-2) := by
  split
  next big =>
    apply max_eq_right
    have coeff : (h+2)*3 ≤ 2*(2*h-t) := by omega
    rw [show H h = 2^(h-2)*2 from pow_step (by omega : 1 ≤ h-1)]
    nlinarith only [Nat.mul_le_mul_right (2^(h-2)) coeff, Nat.zero_le ((2*h-t)*2^t)]
  next small =>
    by_cases start : last h ≤ t
    · exact plateau size start room
    · unfold last at start
      have e : t = 1 := by omega
      subst t
      have cap : h ≤ 7 := by omega
      interval_cases h <;> decide

theorem capped (size : 5 ≤ h) (pos : 1 ≤ t) (room : t+2 ≤ h) :
    limit h (min t (last h)) = limit h t := by
  rcases le_total t (last h) with le|le
  · rw [min_eq_left le]
  · have late : ¬ 2*t+6 ≤ h := by unfold last at le; omega
    rw [min_eq_right le, plateau size le_rfl (last_range size).2, crossing size pos room,
      ite_eq_right late]

theorem descend (v : Active h t) : 2*limit (h-1) (t-2) < limit h t := by
  have ht := v.min
  have hs := v.room
  have left : 2*((h-1+2)*3*2^(h-1-2)) < (h+2)*3*2^(h-2) := by
    have e : 2^(h-2) = 2^(h-1-2)*2 := by rw [← pow_succ, show h-1-2+1 = h-2 by omega]
    rw [e]
    nlinarith only [Nat.mul_lt_mul_of_pos_right (show h-1+2 < h+2 by omega)
      (show 0 < 2^(h-1-2) by positivity)]
  have right : 2*((2*(h-1)-(t-2))*(H (h-1)+2^(t-2))) < (2*h-t)*(H h+2^t) := by
    have e : 2^t = 2^(t-2)*4 := by
      rw [show (4 : ℕ) = 2^2 by decide, ← pow_add, show t-2+2 = t by omega]
    rw [show 2*(h-1)-(t-2) = 2*h-t by omega, show H h = H (h-1)*2 from
      pow_step (by omega : 1 ≤ h-1), e]
    have hw : 0 < 2*h-t := by omega
    nlinarith only [show 0 < (2*h-t)*2^(t-2) by positivity]
  unfold limit cutoff
  omega

end SignProjection.Length
