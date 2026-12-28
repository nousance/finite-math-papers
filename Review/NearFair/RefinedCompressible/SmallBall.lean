module

public import Review.NearFair.Compressible.Main

@[expose] public section

/-!
# Small-ball refinements for the second and third scales

These are consequences of the proved Bernoulli Rogozin and Sperner inputs.
No normal-approximation or Berry--Esseen premise is introduced.
-/

namespace NearFair.RefinedCompressible

open Tikhomirov Finset Compressible TailSmallBall

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sqrt_min_bias_ge {p : ℝ} (hp0 : (99 : ℝ) / 200 ≤ p)
    (hp1 : p ≤ (101 : ℝ) / 200) : (7 : ℝ) / 10 ≤ Real.sqrt (min p (1 - p)) := by
  apply Real.le_sqrt_of_sq_le
  exact le_min (by nlinarith) (by nlinarith)

theorem unit_net_point_small_radius {p ν r : ℝ}
    (hp0 : (99 : ℝ) / 200 ≤ p) (hp1 : p ≤ (101 : ℝ) / 200)
    (hν : ν ≤ 1 / 200) (hr : 0 < r) (hr1 : r ≤ 1 / 100)
    (y y' : ι → ℝ) (hy : l2norm y = 1) (hd : l2norm (y - y') ≤ 2 * ν) :
    signLevy p y' r ≤ max p (1 - p) := by
  by_cases hlarge : ∃ i, r < |y' i|
  · obtain ⟨i, hi⟩ := hlarge
    exact signLevy_le_of_one_large (by linarith) (by linarith)
      (le_max_left _ _) (le_max_right _ _) y' i hi
  · push Not at hlarge
    have hn : (99 : ℝ) / 100 ≤ l2norm y' := by
      have h := (Tikhomirov.Compressible.abs_l2norm_sub_le y y').trans hd
      rw [hy] at h
      have ht := (abs_le.mp h).2
      linarith
    have hroot := sqrt_min_bias_ge hp0 hp1
    have hden : (693 : ℝ) / 1000 ≤ Real.sqrt (min p (1 - p)) * l2norm y' := by
      have h := mul_le_mul hroot hn (by norm_num) (Real.sqrt_nonneg _)
      norm_num at h
      exact h
    have hbound := signLevy_le (p := p) (R := r) (t := r)
      (by linarith) (by linarith) y' hr (by linarith) hlarge (by linarith)
    have hquarter : 12 * r / (Real.sqrt (min p (1 - p)) * l2norm y') ≤ (1 : ℝ) / 4 := by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith
    exact (hbound.trans hquarter).trans
      ((nearFair_numeric_bounds hp0 hp1).1.trans (nearFair_numeric_bounds hp0 hp1).2.1.le |>.trans
        (nearFair_numeric_bounds hp0 hp1).2.2)

/-- The spread-out scale tail. `D` is the product `λ τᵢ` in S2 and S3. -/
theorem scale_tail_quarter {p K ν D : ℝ}
    (hp0 : (99 : ℝ) / 200 ≤ p) (hp1 : p ≤ (101 : ℝ) / 200)
    (hK : 1 ≤ K) (hD : 0 < D) (hν0 : 0 ≤ ν) (hν : ν ≤ D / (1000 * K))
    (w : ι → ℝ) (hw : ∀ i, |w i| ≤ D / 144 + 2 * ν)
    (hn : D - 2 * ν ≤ l2norm w) : signLevy p w (22 * K * ν) ≤ 1 / 4 := by
  have hK0 : 0 < K := by linarith
  have hKν : K * ν ≤ D / 1000 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 1000 * K)).mp hν
    nlinarith
  have hνK : ν ≤ K * ν := by simpa using mul_le_mul_of_nonneg_right hK hν0
  have hν' : ν ≤ D / 1000 := hνK.trans hKν
  have hw' : ∀ i, |w i| ≤ D / 80 := by intro i; have h := hw i; linarith
  have hnorm : (499 : ℝ) / 500 * D ≤ l2norm w := by linarith
  have hroot := sqrt_min_bias_ge hp0 hp1
  have hden : (3493 : ℝ) / 5000 * D ≤ Real.sqrt (min p (1 - p)) * l2norm w := by
    have h := mul_le_mul hroot hnorm (by positivity) (Real.sqrt_nonneg _)
    nlinarith
  have hbound := signLevy_le (p := p) (R := D / 80) (t := 22 * K * ν)
    (by linarith) (by linarith) w (by positivity : (0 : ℝ) < D / 80)
    (by nlinarith : 22 * K * ν ≤ 2 * (D / 80)) hw' (by nlinarith)
  refine hbound.trans ?_
  apply (div_le_iff₀ (by nlinarith)).mpr
  nlinarith

theorem scale_typeB_net_point {p K ν D : ℝ}
    (hp0 : (99 : ℝ) / 200 ≤ p) (hp1 : p ≤ (101 : ℝ) / 200)
    (hK : 1 ≤ K) (hD : 0 < D) (hν0 : 0 ≤ ν) (hν : ν ≤ D / (1000 * K))
    (y y' : ι → ℝ) (S : Finset ι) (hd : l2norm (y - y') ≤ 2 * ν)
    (hsmall : ∀ i ∈ S, |y i| ≤ D / 144) (hnorm : D ≤ l2norm (restrictTo S y)) :
    signLevy p y' (22 * K * ν) ≤ 1 / 4 := by
  have hw : ∀ i, |restrictTo S y' i| ≤ D / 144 + 2 * ν := by
    intro i
    by_cases hi : i ∈ S
    · rw [restrictTo, ite_eq_left hi]
      have h := hsmall i hi
      have he := (abs_coord_le_l2norm (y - y') i).trans hd
      change |y i - y' i| ≤ 2 * ν at he
      have htri := abs_sub (y i) (y i - y' i)
      rw [sub_sub_cancel] at htri
      linarith
    · simp only [restrictTo, ite_eq_right hi, abs_zero]
      positivity
  have hn : D - 2 * ν ≤ l2norm (restrictTo S y') := by
    have hd' : l2norm (restrictTo S y - restrictTo S y') ≤ 2 * ν := by
      rw [← restrictTo_sub]
      exact (l2norm_restrict_le S (y - y')).trans hd
    have h := (Tikhomirov.Compressible.abs_l2norm_sub_le (restrictTo S y) (restrictTo S y')).trans hd'
    have ht := (abs_le.mp h).2
    linarith
  exact (signLevy_le_restrict (by linarith) (by linarith) y' S _).trans
    (scale_tail_quarter hp0 hp1 hK hD hν0 hν (restrictTo S y') hw hn)

theorem scale_typeA_net_point {p K ν τ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : (22 * K + 2) * ν < τ) (y y' : ι → ℝ) (S : Finset ι)
    (hS : S.Nonempty) (hlarge : ∀ i ∈ S, τ ≤ |y i|) (hd : l2norm (y - y') ≤ 2 * ν) :
    signLevy p y' (22 * K * ν) ≤ (S.card.choose (S.card / 2) : ℝ) * max p (1 - p) ^ S.card := by
  apply signLevy_le_choose hp0 hp1 (le_max_left _ _) (le_max_right _ _) y' S hS
  intro i hi
  have h := hlarge i hi
  have he := (abs_coord_le_l2norm (y - y') i).trans hd
  change |y i - y' i| ≤ 2 * ν at he
  have htri := abs_add_le (y i - y' i) (y' i)
  rw [sub_add_cancel] at htri
  nlinarith

theorem seven_coordinate_rate {p : ℝ} (hp0 : (99 : ℝ) / 200 ≤ p)
    (hp1 : p ≤ (101 : ℝ) / 200) :
    (35 : ℝ) * max p (1 - p) ^ 7 ≤ (733 : ℝ) / 2500 := by
  have hh := max_le hp1 (show 1 - p ≤ (101 : ℝ) / 200 by linarith)
  have hp := pow_le_pow_left₀ (by linarith [le_max_left p (1 - p)] : (0 : ℝ) ≤ max p (1 - p)) hh 7
  norm_num at hp
  linarith

theorem nine_coordinate_rate {p : ℝ} (hp0 : (499 : ℝ) / 1000 ≤ p)
    (hp1 : p ≤ (501 : ℝ) / 1000) :
    (126 : ℝ) * max p (1 - p) ^ 9 ≤ (1253 : ℝ) / 5000 := by
  have hh := max_le hp1 (show 1 - p ≤ (501 : ℝ) / 1000 by linarith)
  have hp := pow_le_pow_left₀ (by linarith [le_max_left p (1 - p)] : (0 : ℝ) ≤ max p (1 - p)) hh 9
  norm_num at hp
  linarith

end

end NearFair.RefinedCompressible
