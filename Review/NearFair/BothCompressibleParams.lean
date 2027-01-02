module

public import Review.NearFair.BothCompressibleEstimate
public import Review.NearFair.Analytic.Kernel

@[expose] public section

/-!
# Parameters chosen before dimension and bias

The choices below make the two-frame net loss uniformly smaller than
`exp(n/8)`. They depend on the fixed frame dimension and the small-ball
radius, and do not depend on the Bernoulli parameter or matrix size.
-/

namespace NearFair

open Tikhomirov Finset
open FiniteMath.NearFair.Analytic

noncomputable section

def frameThetaRoot (d : ℕ) : ℝ := 1 / (100 * ((d : ℝ) + 3))

def frameNetRoot (d : ℕ) (G : ℝ) : ℝ := 1 / (100 * (G + d + 3))

theorem frameThetaRoot_pos (d : ℕ) : 0 < frameThetaRoot d := by
  unfold frameThetaRoot
  positivity

theorem frameThetaRoot_le_one (d : ℕ) : frameThetaRoot d ≤ 1 := by
  unfold frameThetaRoot
  apply (div_le_one (by positivity)).mpr
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

theorem frameNetRoot_pos (d : ℕ) {G : ℝ} (hG : 0 ≤ G) : 0 < frameNetRoot d G := by
  unfold frameNetRoot
  positivity

theorem frameNetRoot_le_hundredth (d : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    frameNetRoot d G ≤ 1 / 100 := by
  unfold frameNetRoot
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem frame_entropy_budget (d : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    2 * frameNetRoot d G * (G + 3) +
      2 * ((d : ℝ) + 3) * frameThetaRoot d + 2 * d * (frameNetRoot d G) ^ 2 ≤ 1 / 8 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr := frameNetRoot_pos d hG
  have hr1 : frameNetRoot d G ≤ 1 := (frameNetRoot_le_hundredth d hG).trans (by norm_num)
  have he : frameNetRoot d G * (G + d + 3) = 1 / 100 := by
    unfold frameNetRoot
    have hden : G + d + 3 ≠ 0 := by positivity
    field_simp
  have ht : ((d : ℝ) + 3) * frameThetaRoot d = 1 / 100 := by
    unfold frameThetaRoot
    have hden : (d : ℝ) + 3 ≠ 0 := by positivity
    field_simp
  have hGpart : frameNetRoot d G * (G + 3) ≤ 1 / 100 := by nlinarith
  have hdpart : (d : ℝ) * frameNetRoot d G ≤ 1 / 100 := by nlinarith
  have hdpart2 : (d : ℝ) * (frameNetRoot d G) ^ 2 ≤ 1 / 100 := by
    have h := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ (d : ℝ) * frameNetRoot d G by positivity)
    nlinarith
  nlinarith

theorem exists_frame_norm_constant (d : ℕ) :
    ∃ K : ℝ, 2 ≤ K ∧ 81 * Real.exp (-K ^ 2 / 64) ≤ ((1 : ℝ) / 2) ^ (2 * d) := by
  obtain ⟨S, hS, hbound⟩ := exists_mul_exp_neg_le
    (B := (81 : ℝ)) (t := ((1 : ℝ) / 2) ^ (2 * d)) (by positivity)
  refine ⟨8 * (S + 1), by linarith, ?_⟩
  have he : -(8 * (S + 1)) ^ 2 / 64 ≤ -S := by nlinarith [sq_nonneg S]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)).trans hbound

theorem exists_frame_nu (d : ℕ) {K t : ℝ} (hK : 2 ≤ K) (ht : 0 < t) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
      ν ≤ 1 ∧ (d : ℝ) * ν ≤ 1 / 4 ∧
        (d : ℝ) * (22 * K * ν) ^ 2 ≤ 25 * t ^ 2 * (frameThetaRoot d) ^ 2 := by
  let ν₀ : ℝ := min (1 / (4 * ((d : ℝ) + 1)))
    (t * frameThetaRoot d / (22 * K * ((d : ℝ) + 1)))
  have hK0 : 0 < K := by linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hθ := frameThetaRoot_pos d
  have hν₀ : 0 < ν₀ := lt_min (by positivity) (by positivity)
  refine ⟨ν₀, hν₀, ?_⟩
  intro ν hν hνcap
  have ha := hνcap.trans (min_le_left _ _)
  have hb := hνcap.trans (min_le_right _ _)
  change ν ≤ 1 / (4 * ((d : ℝ) + 1)) at ha
  change ν ≤ t * frameThetaRoot d / (22 * K * ((d : ℝ) + 1)) at hb
  have ha' := (le_div_iff₀ (by positivity)).mp ha
  have hb' := (le_div_iff₀ (by positivity)).mp hb
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have habs : 0 ≤ 22 * K * ν * ((d : ℝ) + 1) := by positivity
  have hb'' : 22 * K * ν * ((d : ℝ) + 1) ≤ t * frameThetaRoot d := by nlinarith only [hb']
  have hs := pow_le_pow_left₀ habs hb'' 2
  have hd1 : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
  have hsq := mul_le_mul_of_nonneg_right hd1 (sq_nonneg (22 * K * ν))
  have he : (22 * K * ν * ((d : ℝ) + 1)) ^ 2 =
      ((d : ℝ) + 1) ^ 2 * (22 * K * ν) ^ 2 := by ring
  rw [he] at hs
  have hnn : 0 ≤ t ^ 2 * (frameThetaRoot d) ^ 2 := by positivity
  nlinarith

theorem exists_frame_delta (d : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ n : ℕ, let k := ⌊(d : ℝ) * δ * n⌋₊
        k ≤ n ∧ (2 * k ≤ n) ∧
          (k : ℝ) ≤ (frameNetRoot d ((3 / ν) ^ d)) ^ 2 * n := by
  let G : ℝ := (3 / ν) ^ d
  let r : ℝ := frameNetRoot d G
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hr : 0 < r := frameNetRoot_pos d hG
  have hr100 : r ≤ 1 / 100 := frameNetRoot_le_hundredth d hG
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  let δ₀ : ℝ := r ^ 2 / ((d : ℝ) + 1)
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδhalf : δ₀ ≤ 1 / 2 := by
    dsimp [δ₀]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  refine ⟨δ₀, hδ₀, hδhalf, ?_⟩
  intro δ hδ hδcap n k
  have hδmul : (d : ℝ) * δ ≤ r ^ 2 := by
    have h := (le_div_iff₀ (by positivity)).mp hδcap
    nlinarith
  have hk : (k : ℝ) ≤ (d : ℝ) * δ * n := Nat.floor_le (by positivity)
  have hkr : (k : ℝ) ≤ r ^ 2 * n := hk.trans
    (mul_le_mul_of_nonneg_right hδmul (Nat.cast_nonneg n))
  have hhalf : 2 * (k : ℝ) ≤ n := by
    have hr2 : 2 * r ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hr2 (Nat.cast_nonneg n)]
  have hkn : 2 * k ≤ n := by exact_mod_cast hhalf
  exact ⟨by omega, hkn, hkr⟩

end

end NearFair
