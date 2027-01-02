module

public import Review.NearFair.ExclusionRecurrence
public import Review.NearFair.CopyRelative

@[expose] public section

/-! # General transfer from a rectangular circuit remainder to its square incompressible part -/

namespace NearFair

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

def RectangularCircuitBound (K : Finset ℕ) (b : ℝ) : Prop :=
  ∃ w C : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧
    ∀ n : ℕ, ∀ p : ℝ, |p - 1 / 2| ≤ w →
      prob (bernMat p (Fin (n - 1)) (Fin n)) (RankDefectWith 1 (NoShortRows K)) ≤ C * b ^ n

theorem exists_circuitFree_incomp_square_bound {K : Finset ℕ} {b a δ ν : ℝ}
    (hRect : RectangularCircuitBound K b) (hb : 0 < b)
    (hbase : 1 / 8 ≤ (51 / 100 : ℝ) * b) (hba : (51 / 100 : ℝ) * b < a)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        prob (bernMat p (Fin n) (Fin n))
          (fun W => CircuitFreeRankDefect 2 K W ∧ HasIncompressibleKernel δ ν W) ≤
            a ^ n := by
  obtain ⟨wR, C, hwR, hwRcap, hC, hR⟩ := hRect
  obtain ⟨wB, L, hwB, _, hL, hrec⟩ := rank_property_incomp_recurrence hδ hδ1 hν hν1
    (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨NB, hNB1, hrec⟩ := hrec 1 (1 / 8) (by norm_num)
  obtain ⟨NP, hpoly⟩ := exists_polynomial_geometric_bound
    (a := (51 : ℝ) / 100 * b) (b := a) (B := 1 + L * C)
    (by positivity) hba (by positivity) 1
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
  have hR' := hR (m + 1) p hpR
  have hdim : m + 1 - 1 = m := by omega
  rw [hdim] at hR'
  have hret : RetainedByRedundantRow (NoShortBoth K (m := m + 1) (n := m + 1))
      (NoShortRows K (m := m) (n := m + 1)) := by
    intro W i hW _ _
    exact noShortRows_dropRow hW.1 i
  have h := hrec (m + 1) m 1 (by omega) (by omega) (by omega) p hpB
    (NoShortBoth K) (NoShortRows K) hret
  have hLR := mul_le_mul_of_nonneg_left hR'
    (show 0 ≤ L * ((1 : ℝ) / 2 + 1 / 100) ^ (m + 1) by positivity)
  have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hLR) (by positivity))
  have hgeom : ((1 : ℝ) / 8) ^ (m + 1) ≤ ((51 : ℝ) / 100 * b) ^ (m + 1) :=
    pow_le_pow_left₀ (by norm_num) hbase _
  have he : L * ((1 : ℝ) / 2 + 1 / 100) ^ (m + 1) * (C * b ^ (m + 1)) =
      L * C * ((51 : ℝ) / 100 * b) ^ (m + 1) := by
    rw [mul_pow]
    norm_num
    ring
  rw [he] at h'
  have h'' := h'.trans (mul_le_mul_of_nonneg_left
    (add_le_add hgeom le_rfl) (by positivity))
  have hP := hpoly (m + 1) (by omega)
  simp only [pow_one, Nat.cast_add, Nat.cast_one] at hP
  calc _ ≤ _ := h''
       _ = (1 + L * C) * ((m : ℝ) + 1) * ((51 : ℝ) / 100 * b) ^ (m + 1) := by ring
       _ ≤ _ := hP

end

end NearFair
