module

public import Review.NearFair.BothCompressible
public import Review.NearFair.PairlessIncompressible

@[expose] public section

/-! # Closed pairless square-matrix remainder at corank two -/

namespace NearFair

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

theorem exists_pairless_square_bound :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        prob (bernMat p (Fin n) (Fin n)) (PairlessRankDefect 2) ≤
          ((49 : ℝ) / 200) ^ n := by
  obtain ⟨ν, hν, hν1, hboth⟩ := exists_both_compressible_bound 2 (by omega)
  obtain ⟨δ, hδ, hδhalf, hboth⟩ := hboth ν hν le_rfl
  obtain ⟨NB, hNB, hboth⟩ := hboth δ hδ le_rfl
  obtain ⟨w, hw, hwcap, NI, hNI, hinc⟩ := exists_pairless_incomp_square_bound hδ hδhalf hν hν1
  obtain ⟨NP, hpoly⟩ := exists_polynomial_geometric_bound
    (a := (6 : ℝ) / 25) (b := (49 : ℝ) / 200) (B := (3 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 0
  refine ⟨w, hw, hwcap, NB + NI + NP, by omega, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hpquarter : 1 / 4 ≤ p := by linarith [(abs_le.mp hp).1]
  have hpthree : p ≤ 3 / 4 := by linarith [(abs_le.mp hp).2]
  have hh0 : 0 ≤ max p (1 - p) := hp0.trans (le_max_left _ _)
  have hhcap : max p (1 - p) ≤ (101 : ℝ) / 200 :=
    max_le (by linarith [(abs_le.mp hp).2]) (by linarith [(abs_le.mp hp).1])
  have hB := hboth n (by omega) p hpquarter hpthree
  change prob (bernMat p (Fin n) (Fin n)) (HasBothCompressibleFrames 2 δ ν) ≤
    (max p (1 - p)) ^ (3 * n) at hB
  rw [pow_mul] at hB
  have hcube : (max p (1 - p)) ^ 3 ≤ (6 : ℝ) / 25 :=
    (pow_le_pow_left₀ hh0 hhcap 3).trans (by norm_num)
  have hB' := hB.trans (pow_le_pow_left₀ (pow_nonneg hh0 3) hcube n)
  have hI := hinc n (by omega) p hp
  have hsplit := prob_pairless_kernel_split (n := n) (d := 2) (δ := δ) (ν := ν) hp0 hp1
  have hP := hpoly n (by omega)
  simp only [pow_zero, mul_one] at hP
  calc
    _ ≤ 2 * ((6 : ℝ) / 25) ^ n + ((6 : ℝ) / 25) ^ n :=
      hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left hI (by norm_num)) hB')
    _ = 3 * ((6 : ℝ) / 25) ^ n := by ring
    _ ≤ _ := hP

end

end NearFair
