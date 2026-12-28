module

public import Review.RareZero.Mask.Concentration
public import Review.NearFair.MaskTail

@[expose] public section

/-!
# Actual zero counts and the exponentially small bad-mask probability

The mask is a product of independent Bernoulli coordinates by
`prob_zeroMask`. Consequently both its counting bound and the inherited
exponential tail apply to the actual zero locations of a ternary vector.
-/

namespace RareZero

open Finset Tikhomirov

noncomputable section

open Classical in
def deletedCount {n : ℕ} (d : Fin n → Bool) : ℕ :=
  (univ.filter fun i => d i = true).card

open Classical in
def zeroCount {n : ℕ} (v : Fin n → Option Bool) : ℕ :=
  (univ.filter fun i => v i = none).card

theorem zeroCount_eq_deletedCount {n : ℕ} (v : Fin n → Option Bool) :
    zeroCount v = deletedCount (zeroMask v) := by
  unfold zeroCount deletedCount
  congr 1
  ext i
  cases h : v i <;> simp [zeroMask, h]

theorem frozenCount_not {n : ℕ} (d : Fin n → Bool) :
    NearFair.frozenCount (fun i => !(d i)) = deletedCount d := by
  unfold NearFair.frozenCount deletedCount
  congr 1
  ext i
  cases d i <;> simp

/-- Equality in law of the actual number of zeros and the Bernoulli mask
count, for every counting event. -/
theorem prob_zeroCount (ρ : ℝ) (n : ℕ) (E : ℕ → Prop) :
    prob (ternaryVec ρ (Fin n)) (fun v => E (zeroCount v)) =
      prob (bernVec ρ (Fin n)) (fun d => E (deletedCount d)) := by
  simp_rw [zeroCount_eq_deletedCount]
  exact prob_zeroMask ρ (fun d => E (deletedCount d))

/-- The binomial union bound for at least `r` deleted coordinates. -/
theorem prob_deletedCount_ge_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (n r : ℕ) :
    prob (bernVec ρ (Fin n)) (fun d => r ≤ deletedCount d) ≤
      (n.choose r : ℝ) * ρ ^ r := by
  have h := Averaging.prob_card_ge_le (α := fun _ : Fin n => Bool)
    (μ := fun _ : Fin n => bern ρ) (fun _ => isLaw_bern hρ0 hρ1)
    (fun i d => d i = true) hρ0 univ
    (fun i _ d d' hh => by rw [hh i le_rfl])
    (fun i _ d => by simp [ind, bern]) r
  convert h using 1 <;> simp only [bernVec, deletedCount, card_univ, Fintype.card_fin]
  congr
  funext d
  congr

theorem prob_zeroCount_ge_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (n r : ℕ) :
    prob (ternaryVec ρ (Fin n)) (fun v => r ≤ zeroCount v) ≤
      (n.choose r : ℝ) * ρ ^ r := by
  rw [prob_zeroCount]
  exact prob_deletedCount_ge_le hρ0 hρ1 n r

/-- A positive zero-density window giving the mask error `4⁻ⁿ`. -/
def zeroWindow (ε : ℝ) : ℝ := 2 * NearFair.thinningWindow ε

theorem zeroWindow_pos {ε : ℝ} (hε : 0 < ε) : 0 < zeroWindow ε := by
  exact mul_pos (by norm_num) (NearFair.thinningWindow_pos hε)

theorem zeroWindow_le {ε : ℝ} (hε : 0 < ε) : zeroWindow ε ≤ ε := by
  have hlog : 0 ≤ 2 * Real.log 2 := by positivity
  have harg : -1 - (2 * Real.log 2) / ε ≤ 0 := by
    have h := div_nonneg hlog hε.le
    linarith
  have he : Real.exp (-1 - (2 * Real.log 2) / ε) ≤ 1 :=
    Real.exp_le_one_iff.mpr harg
  unfold zeroWindow NearFair.thinningWindow
  nlinarith [mul_le_mul_of_nonneg_left he hε.le]

/-- The inherited mask tail under the exact retention parameter `1-ρ`. -/
theorem prob_retained_frozen_ge_le_four_inv {ρ ε : ℝ}
    (hε : 0 < ε) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ρ ≤ zeroWindow ε)
    (n r : ℕ) (hr : ε * (n : ℝ) ≤ r) :
    prob (bernVec (1 - ρ) (Fin n)) (fun θ => r ≤ NearFair.frozenCount θ) ≤
      (1 / 4 : ℝ) ^ n := by
  have hp : 1 / 2 - NearFair.thinningWindow ε ≤ (1 - ρ) / 2 := by
    unfold zeroWindow at hρ
    linarith
  have h := NearFair.prob_thinning_frozen_ge_le_four_inv hε
    (by linarith : 0 ≤ (1 - ρ) / 2) (by linarith : (1 - ρ) / 2 ≤ 1 / 2)
    hp n r hr
  simpa only [show (2 : ℝ) * ((1 - ρ) / 2) = 1 - ρ by ring] using h

theorem prob_deletedCount_ge_le_four_inv {ρ ε : ℝ}
    (hε : 0 < ε) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ρ ≤ zeroWindow ε)
    (n r : ℕ) (hr : ε * (n : ℝ) ≤ r) :
    prob (bernVec ρ (Fin n)) (fun d => r ≤ deletedCount d) ≤ (1 / 4 : ℝ) ^ n := by
  have he := expect_bernVec_not ρ (fun θ : Fin n → Bool => ind (r ≤ NearFair.frozenCount θ))
  simp_rw [frozenCount_not] at he
  change prob (bernVec ρ (Fin n)) (fun d => r ≤ deletedCount d) =
    prob (bernVec (1 - ρ) (Fin n)) (fun θ => r ≤ NearFair.frozenCount θ) at he
  rw [he]
  exact prob_retained_frozen_ge_le_four_inv hε hρ0 hρ1 hρ n r hr

theorem prob_zeroCount_ge_le_four_inv {ρ ε : ℝ}
    (hε : 0 < ε) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : ρ ≤ zeroWindow ε)
    (n r : ℕ) (hr : ε * (n : ℝ) ≤ r) :
    prob (ternaryVec ρ (Fin n)) (fun v => r ≤ zeroCount v) ≤ (1 / 4 : ℝ) ^ n := by
  rw [prob_zeroCount]
  exact prob_deletedCount_ge_le_four_inv hε hρ0 hρ1 hρ n r hr

end

end RareZero
