module

public import Review.RareZero.Rounding.Ternary
public import Review.RareZero.Mask.Concentration
public import Review.Tikhomirov.Rogozin.Main
public import Review.Tikhomirov.Rounding.ThresholdBound

@[expose] public section

/-!
# A uniform threshold bound for incompressible ternary vectors

The zero-mask representation and the fair-coordinate Sperner inequality
give an explicit concentration bound. Averaging over the mask uses the
exact binomial reciprocal-moment estimate, so no exceptional mask and no
unproved ternary Rogozin inequality are needed.
-/

namespace RareZero

open Finset Tikhomirov
open Tikhomirov.Rogozin

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The reciprocal moment of the number of retained coordinates in a fixed
set. This includes empty retained sets. -/
theorem expect_retained_inv_succ_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (I : Finset ι) :
    (∑ θ : ι → Bool, bernVec q ι θ *
      (1 / (((I.filter fun i => θ i = true).card : ℝ) + 1))) ≤
        1 / (((I.card : ℝ) + 1) * q) := by
  have hw1 : ∀ _i : ι, ∑ b, bern q b = 1 := fun _ => by simp [bern]
  have hcoord : ∀ i ∈ I, q ≤
      ∑ θ : ι → Bool, pw (fun _ : ι => bern q) θ *
        (if θ i = true then 1 else 0) := by
    intro i _
    rw [sum_pw_coord hw1 i (fun b => if b = true then (1 : ℝ) else 0)]
    simp [bern]
  have hφ : ∀ j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
    fun j => one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have h := sum_pw_count_le (w := fun _ : ι => bern q)
    (fun _ b => (isLaw_bern hq0.le hq1).nonneg b) hw1
    (fun i : ι => i) (fun i θ => θ i = true)
    (fun i θ θ' h => by rw [h i rfl]) hq0.le hq1 I hcoord
    (fun j => 1 / ((j : ℝ) + 1)) hφ
  exact h.trans (sum_lazyW_inv_succ_le I hq0 hq1)

/-- Averaging the central-binomial coefficient over independent retention.
The constant is uniform even when the selected set is empty. -/
theorem expect_retained_halfChoose_le {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (I : Finset ι) :
    (∑ θ : ι → Bool, bernVec q ι θ * halfChoose (I.filter fun i => θ i = true).card) ≤
      1 / Real.sqrt (((I.card : ℝ) + 1) * q) := by
  let s := Real.sqrt (((I.card : ℝ) + 1) * q)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hss : s * s = ((I.card : ℝ) + 1) * q :=
    Real.mul_self_sqrt (by positivity)
  have hw := isLaw_bernVec hq0.le hq1 ι
  have hinv := expect_retained_inv_succ_le hq0 hq1 I
  rw [← hss] at hinv
  have heq : s * (1 / (s * s)) = 1 / s := by
    field_simp
  calc (∑ θ : ι → Bool, bernVec q ι θ * halfChoose (I.filter fun i => θ i = true).card)
      ≤ ∑ θ : ι → Bool, bernVec q ι θ *
        ((1 / s + s * (1 / (((I.filter fun i => θ i = true).card : ℝ) + 1))) / 2) :=
          sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (halfChoose_le _ hs) (hw.nonneg θ)
    _ = (1 / s * ∑ θ : ι → Bool, bernVec q ι θ + s *
        ∑ θ : ι → Bool, bernVec q ι θ *
          (1 / (((I.filter fun i => θ i = true).card : ℝ) + 1))) / 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      conv_rhs => rw [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun θ _ => by ring
    _ ≤ (1 / s * 1 + s * (1 / (s * s))) / 2 := by
      rw [hw.sum_one]
      gcongr
    _ = 1 / Real.sqrt (((I.card : ℝ) + 1) * q) := by
      rw [heq]
      dsimp [s]
      ring

/-- At a fixed retention mask, the ordinary fair-bit bound applies to all
retained coefficients. The radius is exactly halved on converting signs
to bits. -/
theorem retained_levy_le_floor (x : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (I : Finset ι) (hx : ∀ i ∈ I, r ≤ |x i|) (θ : ι → Bool) (t : ℝ) :
    levy (bernVec (1 / 2) ι) (fun b => Tikhomirov.bsum x (fun i => b i && θ i)) (t / 2) ≤
      ((⌊t / r⌋₊ + 1 : ℕ) : ℝ) * halfChoose (I.filter fun i => θ i = true).card := by
  let a : ι → ℝ := fun i => if θ i then x i else 0
  have heq : (fun b => Tikhomirov.bsum x (fun i => b i && θ i)) =
      fun b => Tikhomirov.bsum a b := by
    funext b
    apply sum_congr rfl
    intro i _
    cases hθ : θ i <;> cases hb : b i <;> simp [a, hθ, hb, bit]
  rw [heq]
  refine levy_le fun lam => ?_
  rw [prob_bernVec_abs]
  have h := pmass_abs_le (μ := fun (_ : ι) => bern (1 / 2))
    (fun _ b => (isLaw_bern (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).nonneg b)
    (fun _ => by norm_num [bern])
    (a := a) (I.filter fun i => θ i = true)
    (fun _ _ b => by cases b <;> norm_num [bern])
    (fun i hi => by simpa [a, (mem_filter.mp hi).2] using hx i (mem_filter.mp hi).1)
    hr (t / 2) lam
  simpa only [pmass, bern, wt, show 2 * (t / 2) / r = t / r by ring] using h

/-- A uniform large-coordinate bound for the actual ternary law, with the
exact binomial denominator and a floor in the numerator. -/
theorem ternaryLevy_le_floor {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (x : ι → ℝ) {r : ℝ} (hr : 0 < r) (I : Finset ι)
    (hx : ∀ i ∈ I, r ≤ |x i|) (t : ℝ) :
    ternaryLevy ρ x t ≤ ((⌊t / r⌋₊ + 1 : ℕ) : ℝ) /
      Real.sqrt (((I.card : ℝ) + 1) * (1 - ρ)) := by
  have hw := isLaw_bernVec (sub_nonneg.mpr hρ1.le) (by linarith : 1 - ρ ≤ 1) ι
  calc ternaryLevy ρ x t ≤ ∑ θ : ι → Bool, bernVec (1 - ρ) ι θ *
        levy (bernVec (1 / 2) ι) (fun b => Tikhomirov.bsum x (fun i => b i && θ i)) (t / 2) :=
          ternaryLevy_le_retained_half hρ0 hρ1.le x t
    _ ≤ ∑ θ : ι → Bool, bernVec (1 - ρ) ι θ *
        (((⌊t / r⌋₊ + 1 : ℕ) : ℝ) * halfChoose (I.filter fun i => θ i = true).card) :=
      sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
        (retained_levy_le_floor x hr I hx θ t) (hw.nonneg θ)
    _ = ((⌊t / r⌋₊ + 1 : ℕ) : ℝ) * ∑ θ : ι → Bool,
        bernVec (1 - ρ) ι θ * halfChoose (I.filter fun i => θ i = true).card := by
      rw [mul_sum]
      exact sum_congr rfl fun θ _ => by ring
    _ ≤ ((⌊t / r⌋₊ + 1 : ℕ) : ℝ) *
        (1 / Real.sqrt (((I.card : ℝ) + 1) * (1 - ρ))) :=
      mul_le_mul_of_nonneg_left
        (expect_retained_halfChoose_le (by linarith : 0 < 1 - ρ)
          (by linarith : 1 - ρ ≤ 1) I) (Nat.cast_nonneg _)
    _ = ((⌊t / r⌋₊ + 1 : ℕ) : ℝ) /
        Real.sqrt (((I.card : ℝ) + 1) * (1 - ρ)) := by ring

/-- The linear-radius form of the preceding bound. -/
theorem ternaryLevy_le_of_abs_ge {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (x : ι → ℝ) {r : ℝ} (hr : 0 < r) (I : Finset ι)
    (hx : ∀ i ∈ I, r ≤ |x i|) {t : ℝ} (ht : r ≤ t) :
    ternaryLevy ρ x t ≤ 2 * (t / r) /
      Real.sqrt (((I.card : ℝ) + 1) * (1 - ρ)) := by
  have htr : 1 ≤ t / r := (one_le_div hr).mpr ht
  have hfloor : ((⌊t / r⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (t / r) := by
    have h := Nat.floor_le (by linarith : 0 ≤ t / r)
    push_cast
    linarith
  exact (ternaryLevy_le_floor hρ0 hρ1 x hr I hx t).trans
    (div_le_div_of_nonneg_right hfloor (Real.sqrt_nonneg _))

/-- Incompressibility gives a uniform linear small-ball bound for
`0 ≤ rho ≤ 1/2`. No lower bound on `delta*n` is required. -/
theorem ternaryLevy_incomp_le {ρ δ ν : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (hδ : 0 < δ) (hν : 0 < ν) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ Incomp n δ ν) {t : ℝ} (ht : ν / Real.sqrt n ≤ t) :
    ternaryLevy ρ x t ≤ (2 / (ν * Real.sqrt (δ / 2))) * t := by
  have hn : 0 < n := Tikhomirov.Rounding.pos_of_mem_sphere hx.1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hδsqrt : 0 < Real.sqrt (δ / 2) := Real.sqrt_pos.mpr (by positivity)
  let I : Finset (Fin n) := univ.filter fun i => ν / Real.sqrt n < |x i|
  have hspread : δ * n < (I.card : ℝ) := Tikhomirov.Rounding.incomp_spread hν hx
  have hbound := ternaryLevy_le_of_abs_ge hρ0 (by linarith : ρ < 1) x
    (div_pos hν hsqrt) I (fun i hi => (mem_filter.mp hi).2.le) ht
  have hroot : Real.sqrt n * Real.sqrt (δ / 2) ≤
      Real.sqrt (((I.card : ℝ) + 1) * (1 - ρ)) := by
    rw [← Real.sqrt_mul hnR.le]
    apply Real.sqrt_le_sqrt
    have hc : 0 ≤ (I.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hnum : 0 ≤ 2 * (t / (ν / Real.sqrt n)) := by
    have ht0 : 0 < t := (div_pos hν hsqrt).trans_le ht
    positivity
  calc ternaryLevy ρ x t
      ≤ 2 * (t / (ν / Real.sqrt n)) /
          Real.sqrt (((I.card : ℝ) + 1) * (1 - ρ)) := hbound
    _ ≤ 2 * (t / (ν / Real.sqrt n)) / (Real.sqrt n * Real.sqrt (δ / 2)) :=
      div_le_div_of_nonneg_left hnum (mul_pos hsqrt hδsqrt) hroot
    _ = (2 / (ν * Real.sqrt (δ / 2))) * t := by
      field_simp

/-- A threshold constant independent of the zero probability throughout
`[0,1/2]`. -/
def ternaryThresholdConstant (δ ν : ℝ) : ℝ :=
  max 1 (2 / (ν * Real.sqrt (δ / 2)))

theorem ternaryThresholdConstant_ge_one (δ ν : ℝ) :
    1 ≤ ternaryThresholdConstant δ ν := le_max_left _ _

/-- **Lemma 3.1_Z**, with an explicit constant and a wider uniform range.
For every `L ≥ max(1, 2/(nu*sqrt(delta/2)))` and every incompressible vector,
the actual ternary threshold is at most `nu/sqrt(n)`, uniformly in
`0 ≤ rho ≤ 1/2`. -/
theorem ternaryThreshold_le_uniform {ρ δ ν L : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 2) (hδ : 0 < δ) (hν : 0 < ν)
    (hL : ternaryThresholdConstant δ ν ≤ L) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ Incomp n δ ν) :
    ternaryThreshold ρ x L ≤ ν / Real.sqrt n := by
  apply ternaryThreshold_le_of_upper ρ x L (div_nonneg hν.le (Real.sqrt_nonneg _))
  intro t ht _
  have ht0 : 0 < t := (div_nonneg hν.le (Real.sqrt_nonneg n)).trans_lt ht
  refine (ternaryLevy_incomp_le hρ0 hρ hδ hν hx ht.le).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hL) ht0.le

#print axioms ternaryLevy_incomp_le
#print axioms ternaryThreshold_le_uniform

end

end RareZero
