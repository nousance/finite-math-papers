module

public import Review.NearFair.Pairless.Main
public import Review.NearFair.PairlessRecurrence
public import Review.NearFair.CopyRelative

@[expose] public section

/-! # Closed incompressible part of the square corank-two remainder -/

namespace NearFair

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

theorem pairlessRankDefect_one_rowDependence {m n : ℕ} (W : Fin m → Fin n → Bool)
    (hW : PairlessRankDefect 1 W) : Pairless.RowDependence W := by
  refine ⟨by have h := hW.1; omega, hW.2.1⟩

theorem exists_pairless_incomp_square_bound {δ ν : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        prob (bernMat p (Fin n) (Fin n))
          (fun W => PairlessRankDefect 2 W ∧ HasIncompressibleKernel δ ν W) ≤
            ((6 : ℝ) / 25) ^ n := by
  obtain ⟨wR, C, hwR, hwRcap, hC, hR⟩ := Pairless.theoremR
  obtain ⟨wB, L, hwB, _, hL, hrec⟩ := pairless_incomp_recurrence hδ hδ1 hν hν1
    (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨NB, hNB1, hrec⟩ := hrec 1 (1 / 8) (by norm_num)
  obtain ⟨NP, hpoly⟩ := exists_polynomial_geometric_bound
    (a := (459 : ℝ) / 2000) (b := (6 : ℝ) / 25) (B := 1 + L * C)
    (by norm_num) (by norm_num) (by positivity) 1
  let w := min wR wB
  have hw : 0 < w := lt_min hwR hwB
  have hwcap : w ≤ 1 / 200 := (min_le_left _ _).trans hwRcap
  refine ⟨w, hw, hwcap, NB + NP + 1, by omega, ?_⟩
  intro n hn p hp
  have hpR : |p - 1 / 2| ≤ wR := hp.trans (min_le_left _ _)
  have hpB : |p - 1 / 2| ≤ wB := hp.trans (min_le_right _ _)
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hn1 : 1 ≤ n := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hR' : prob (bernMat p (Fin m) (Fin (m + 1))) (PairlessRankDefect 1) ≤
      C * ((9 : ℝ) / 20) ^ (m + 1) := by
    have h := hR (m + 1) p hpR
    have hdim : m + 1 - 1 = m := by omega
    rw [hdim] at h
    exact (prob_mono (isLaw_bernMat hp0 hp1 (Fin m) (Fin (m + 1))).nonneg
      (pairlessRankDefect_one_rowDependence (m := m) (n := m + 1))).trans h
  have h := hrec (m + 1) m 1 (by omega) (by omega) (by omega) p hpB
  have hLR := mul_le_mul_of_nonneg_left hR'
    (show 0 ≤ L * ((1 : ℝ) / 2 + 1 / 100) ^ (m + 1) by positivity)
  have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hLR) (by positivity))
  have hgeom : ((1 : ℝ) / 8) ^ (m + 1) ≤ ((459 : ℝ) / 2000) ^ (m + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have he : L * ((1 : ℝ) / 2 + 1 / 100) ^ (m + 1) * (C * ((9 : ℝ) / 20) ^ (m + 1)) =
      L * C * ((459 : ℝ) / 2000) ^ (m + 1) := by
    rw [show (459 : ℝ) / 2000 = (1 / 2 + 1 / 100) * (9 / 20) by norm_num, mul_pow]
    ring
  rw [he] at h'
  have h'' := h'.trans (mul_le_mul_of_nonneg_left
    (add_le_add hgeom le_rfl) (by positivity))
  have hP := hpoly (m + 1) (by omega)
  simp only [pow_one, Nat.cast_add, Nat.cast_one] at hP
  calc _ ≤ _ := h''
       _ = (1 + L * C) * ((m : ℝ) + 1) * ((459 : ℝ) / 2000) ^ (m + 1) := by ring
       _ ≤ _ := hP

end

end NearFair
