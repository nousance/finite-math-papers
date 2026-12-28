module

public import Review.BinaryProductProof.Spectrum

@[expose] public section

/-!
# Arithmetic above the second deletion cutoff

The endpoint comparison in `Boundary.last` leaves four rows of slack.
The gap at the first cutoff is sharp at h = 5.
-/

namespace SignProjection.Spectrum
open Hierarchy

theorem abundant {h a b : ℕ} (hs : 5 ≤ h) (le : b ≤ 2*h) (large : cutoff h 2 < a*b) :
    H h + 8 < 2*a ∧ (h-1)*(H h+2) < (a-2)*(h+1) := by
  have base : Boundary.second h < a*(2*h) := by
    have he : Boundary.second h = (2*h-2)*(H h+2^2) := by
      unfold Boundary.second
      rw [show 2*h-2 = 2*(h-1) by omega]
      rfl
    rw [he]
    exact lt_of_le_of_lt (le_max_right _ _) (large.trans_le (Nat.mul_le_mul_left a le))
  have rows : (h-1)*(H h+2) + 4*(h+1) < a*(h+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2*h)
    have endpt := Boundary.last hs
    unfold Boundary.first at endpt
    nlinarith only [endpt, Nat.mul_lt_mul_of_pos_left base (Nat.succ_pos h)]
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=h+1)
    nlinarith only [rows, Nat.mul_le_mul_right (H h) (show h+1 ≤ 2*(h-1) by omega),
      Nat.zero_le (h-1)]
  · nlinarith only [rows, Nat.mul_le_mul_right (h+1) (show a ≤ a-2+2 by omega), Nat.zero_le h]

lemma cut_mono {h : ℕ} (hs : 5 ≤ h) : cutoff h 2 ≤ cutoff h 1 := by
  unfold cutoff
  apply max_le_max le_rfl
  rw [show 2*h-2 = 2*(h-1) by omega]
  exact Boundary.pair_le hs

lemma gap {h : ℕ} (hs : 5 ≤ h) :
    16*cutoff h 1 + 2^h ≤ 16*(2*h*(H h+1)) := by
  have step : 2^h = H h*2 := pow_step (by omega)
  have left : 16*((h+2)*3*2^(h-2)) + 2^h ≤ 16*(2*h*(H h+1)) := by
    by_cases big : 7 ≤ h
    · have e : H h = 2^(h-2)*2 := pow_step (by omega : 1 ≤ h-1)
      rw [step, e]
      nlinarith only [Nat.mul_le_mul_right (2^(h-2)) big, Nat.zero_le (2^(h-2)), hs]
    · interval_cases h <;> decide
  have right : 16*((2*h-1)*(H h+2^1)) + 2^h ≤ 16*(2*h*(H h+1)) := by
    nlinarith only [step, Boundary.growth hs, hs,
      congrArg (· * (H h+2)) (show 2*h = 2*h-1+1 by omega)]
  unfold cutoff
  omega

end SignProjection.Spectrum
