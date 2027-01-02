module

public import Review.NearFair.General.UniformRatesExtra
public import Review.NearFair.ThirdPairBounds
public import Review.NearFair.Analytic.OneSidedFrame
public import Review.NearFair.Analytic.OneSidedFrameNumerics

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

def CircuitRowRate (K : Finset ℕ) (a : ℕ) (b : ℝ) : Prop :=
  UniformExp (fun n p => prob (bernMat p (Fin (n - a)) (Fin n))
    (RankDefectWith 1 (NoShortRows K))) b

def WideNoThetaDefect {m n : ℕ} (W : Fin m → Fin n → Bool) : Prop :=
  (signMatrixRect W).rank + 2 ≤ m ∧ NoProportionalRows (signMatrixRect W) ∧ NoThetaRows W

theorem uniformExp_wide_noCircuits_incompressible (a : ℕ)
    {δ ν : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hR : CircuitRowRate {4, 6} (a + 1) (7 / 25)) :
    UniformExp (fun n p => prob (bernMat p (Fin (n - a)) (Fin n))
      (fun W => RankDefectWith 2 (NoShortRows {4, 6}) W ∧
        HasIncompressibleKernel δ ν W)) (143 / 1000) := by
  obtain ⟨wR, C, hwR, hwRc, hC, NR, hR⟩ := hR
  obtain ⟨wB, L, hwB, _, hL, hrec⟩ := rank_property_incomp_recurrence
    hδ hδ1 hν hν1 (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨NB, _, hrec⟩ := hrec (a + 1) (357 / 2500) (by norm_num)
  obtain ⟨NP, hpoly⟩ := exists_polynomial_geometric_bound
    (a := (357 : ℝ) / 2500) (b := (143 : ℝ) / 1000) (B := 1 + L * C)
    (by norm_num) (by norm_num) (by positivity) 1
  refine ⟨min wR wB, 1, lt_min hwR hwB, (min_le_left _ _).trans hwRc,
    by norm_num, NR + NB + NP + a + 1, ?_⟩
  intro n hn p hp
  have hpR := hp.trans (min_le_left wR wB)
  have hpB := hp.trans (min_le_right wR wB)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - a ≠ 0)
  have hdim : n - (a + 1) = m := by omega
  have hR' := hR n (by omega) p hpR
  dsimp only at hR' ⊢
  rw [hdim] at hR'
  have hrec' := hrec n m 1 (by omega) (by omega) (by omega) p hpB
    (NoShortRows {4, 6}) (NoShortRows {4, 6}) (noShortRows_retained {4, 6})
  have hLR := mul_le_mul_of_nonneg_left hR'
    (show 0 ≤ L * ((1 : ℝ) / 2 + 1 / 100) ^ n by positivity)
  have h' := hrec'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hLR) (by positivity))
  have he : L * ((1 : ℝ) / 2 + 1 / 100) ^ n * (C * ((7 : ℝ) / 25) ^ n) =
      L * C * ((357 : ℝ) / 2500) ^ n := by
    rw [show (357 : ℝ) / 2500 = (1 / 2 + 1 / 100) * (7 / 25) by norm_num, mul_pow]
    ring
  rw [he] at h'
  have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
  have hP := hpoly n (by omega)
  simp only [pow_one] at hP
  rw [hm]
  simp only [one_mul]
  calc _ ≤ _ := h'
       _ ≤ (n : ℝ) * (((357 : ℝ) / 2500) ^ n + L * C * ((357 : ℝ) / 2500) ^ n) :=
         mul_le_mul_of_nonneg_right hmn (by positivity)
       _ = (1 + L * C) * (n : ℝ) * ((357 : ℝ) / 2500) ^ n := by ring
       _ ≤ _ := hP

theorem uniformExp_wide_noCircuits {a : ℕ} (ha : 1 ≤ a)
    (hR : CircuitRowRate {4, 6} (a + 1) (7 / 25)) :
    UniformExp (fun n p => prob (bernMat p (Fin (n - a)) (Fin n))
      (RankDefectWith 2 (NoShortRows {4, 6}))) (143 / 1000) := by
  obtain ⟨ν, hν, hν1, hframe⟩ := exists_one_sided_compressible_bound 3 (by norm_num)
  obtain ⟨δ, hδ, hδhalf, hframe⟩ := hframe ν hν le_rfl
  obtain ⟨NB, _, hframe⟩ := hframe δ hδ le_rfl a
  have hinc := uniformExp_wide_noCircuits_incompressible a hδ hδhalf hν hν1 hR
  have hcomp : UniformExp (fun n p => prob (bernMat p (Fin (n - a)) (Fin n))
      (fun W => HasCompressibleFrame 3 δ ν (signMatrixRect W))) (27 / 200) := by
    refine ⟨1 / 1000, 1, by norm_num, by norm_num, by norm_num, NB + a, ?_⟩
    intro n hn p hp
    have hf := hframe n (by omega) (n - a) (by omega) (by omega) p (hp.trans (by norm_num))
    simpa only [one_mul] using hf.trans (one_frame_three_power_le n hp)
  have hsum := uniformExp_add (by norm_num : (0 : ℝ) ≤ 143 / 1000)
    (by norm_num : (0 : ℝ) ≤ 27 / 200) hinc hcomp
  norm_num only [show max ((143 : ℝ) / 1000) (27 / 200) = 143 / 1000 by norm_num] at hsum
  apply uniformExp_of_le (w₀ := 1 / 1000) (N₀ := a) (by norm_num) _ hsum
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (n - a)) (Fin n)
  have hcover (W : Fin (n - a) → Fin n → Bool) (hW : RankDefectWith 2 (NoShortRows {4, 6}) W) :
      (RankDefectWith 2 (NoShortRows {4, 6}) W ∧ HasIncompressibleKernel δ ν W) ∨
        HasCompressibleFrame 3 δ ν (signMatrixRect W) := by
    by_cases hi : HasIncompressibleKernel δ ν W
    · exact Or.inl ⟨hW, hi⟩
    · apply Or.inr
      apply hasCompressibleFrame_of_no_incompressible W _ hi
      have hr := hW.1
      omega
  exact (prob_mono hlaw.nonneg hcover).trans (prob_or_le hlaw.nonneg _ _)

theorem wide_noTheta_cover {m n : ℕ} (W : Fin (m + 1) → Fin n → Bool)
    (hW : WideNoThetaDefect W) :
    RankDefectWith 2 (NoShortRows {4, 6}) W ∨ ThirdRowObstruction W := by
  classical
  by_cases h4 : HasBalancedCircuit 4 W
  · exact Or.inr (four_circuit_third_delete_cover W hW.1 hW.2.1 hW.2.2 h4)
  by_cases h6 : HasBalancedCircuit 6 W
  · exact Or.inr (six_circuit_third_delete_cover W hW.1 hW.2.1 h4 h6)
  refine Or.inl ⟨hW.1, hW.2.1, ?_⟩
  intro k hk
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact h4
  · exact h6

theorem prob_wide_noTheta_decomposition {m n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernMat p (Fin (m + 1)) (Fin n)) WideNoThetaDefect ≤
      prob (bernMat p (Fin (m + 1)) (Fin n)) (RankDefectWith 2 (NoShortRows {4, 6})) +
      prob (bernMat p (Fin (m + 1)) (Fin n)) ThirdRowObstruction := by
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)
  exact (prob_mono hlaw.nonneg wide_noTheta_cover).trans (prob_or_le hlaw.nonneg _ _)

end
end NearFair.General
