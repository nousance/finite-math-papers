module

public import Review.NearFair.General.ThirdWideNumeric
public import Review.NearFair.General.ThetaRetention
public import Review.NearFair.BothCompressible
public import Review.NearFair.PairlessRecurrence

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

def NoThetaRankThree {n : ℕ} (W : Fin n → Fin n → Bool) : Prop :=
  (signMatrixRect W).rank + 3 ≤ n ∧ PairlessNoThetaRows W ∧
    PairlessNoThetaRows (fun j i => W i j)

theorem uniformExp_rankThree_noTheta_incompressible
    {δ ν : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hwide : UniformExp (fun n p => prob (bernMat p (Fin (n - 1)) (Fin n))
      WideNoThetaDefect) (29 / 200)) :
    UniformExp (fun n p => prob (bernMat p (Fin n) (Fin n))
      (fun W => RankDefectWith 3 PairlessNoThetaRows W ∧
        HasIncompressibleKernel δ ν W)) (73 / 1000) := by
  obtain ⟨wR, C, hwR, hwRc, hC, NR, hR⟩ := hwide
  obtain ⟨wB, L, hwB, _, hL, hrec⟩ := rank_property_incomp_recurrence
    hδ hδ1 hν hν1 (by norm_num : (0 : ℝ) < 1 / 3200)
  obtain ⟨NB, _, hrec⟩ := hrec 1 (363 / 5000) (by norm_num)
  obtain ⟨NP, hpoly⟩ := exists_polynomial_geometric_bound
    (a := (363 : ℝ) / 5000) (b := (73 : ℝ) / 1000) (B := 1 + L * C)
    (by norm_num) (by norm_num) (by positivity) 1
  refine ⟨min wR wB, 1, lt_min hwR hwB, (min_le_left _ _).trans hwRc,
    by norm_num, NR + NB + NP + 1, ?_⟩
  intro n hn p hp
  have hpR := hp.trans (min_le_left wR wB)
  have hpB := hp.trans (min_le_right wR wB)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hR' := hR (m + 1) (by omega) p hpR
  change prob (bernMat p (Fin m) (Fin (m + 1)))
    (RankDefectWith 2 PairlessNoThetaRows) ≤ C * ((29 : ℝ) / 200) ^ (m + 1) at hR'
  have hrec' := hrec (m + 1) m 2 (by omega) (by omega) (by omega) p hpB
    PairlessNoThetaRows PairlessNoThetaRows pairlessNoThetaRows_retained
  have hLR := mul_le_mul_of_nonneg_left hR'
    (show 0 ≤ L * ((1 : ℝ) / 2 + 1 / 3200) ^ (m + 1) by positivity)
  have h' := hrec'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hLR) (by positivity))
  have hprod : ((1 : ℝ) / 2 + 1 / 3200) * (29 / 200) ≤ 363 / 5000 := by norm_num
  have he : L * ((1 : ℝ) / 2 + 1 / 3200) ^ (m + 1) *
      (C * ((29 : ℝ) / 200) ^ (m + 1)) ≤ L * C * ((363 : ℝ) / 5000) ^ (m + 1) := by
    calc _ = L * C * (((1 : ℝ) / 2 + 1 / 3200) * (29 / 200)) ^ (m + 1) := by
           rw [mul_pow]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left
           (pow_le_pow_left₀ (by positivity) hprod _) (by positivity)
  have hP := hpoly (m + 1) (by omega)
  simp only [pow_one, Nat.cast_add, Nat.cast_one] at hP
  simp only [one_mul]
  calc _ ≤ _ := h'
       _ ≤ ((m : ℝ) + 1) * (((363 : ℝ) / 5000) ^ (m + 1) +
           L * C * ((363 : ℝ) / 5000) ^ (m + 1)) :=
         mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)
       _ = (1 + L * C) * ((m : ℝ) + 1) * ((363 : ℝ) / 5000) ^ (m + 1) := by ring
       _ ≤ _ := hP

theorem prob_noTheta_rankThree_kernel_split {n : ℕ} {p δ ν : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernMat p (Fin n) (Fin n)) NoThetaRankThree ≤
      2 * prob (bernMat p (Fin n) (Fin n))
        (fun W => RankDefectWith 3 PairlessNoThetaRows W ∧ HasIncompressibleKernel δ ν W) +
      prob (bernMat p (Fin n) (Fin n)) (HasBothCompressibleFrames 3 δ ν) := by
  let μ := bernMat p (Fin n) (Fin n)
  let A := fun W : Fin n → Fin n → Bool =>
    RankDefectWith 3 PairlessNoThetaRows W ∧ HasIncompressibleKernel δ ν W
  let B := fun W : Fin n → Fin n → Bool => A (fun j i => W i j)
  let C := HasBothCompressibleFrames 3 δ ν (n := n)
  have hlaw := isLaw_bernMat hp0 hp1 (Fin n) (Fin n)
  have hcover : ∀ W, NoThetaRankThree W → A W ∨ B W ∨ C W := by
    intro W hW
    rcases rank_defect_kernel_cases W hW.1 with hr | hl | hc
    · exact Or.inl ⟨⟨hW.1, hW.2.1⟩, hr⟩
    · apply Or.inr ∘ Or.inl
      refine ⟨⟨?_, hW.2.2⟩, hl⟩
      simpa only [show signMatrixRect (fun j i => W i j) = (signMatrixRect W).transpose from rfl,
        Matrix.rank_transpose] using hW.1
    · exact Or.inr (Or.inr hc)
  have h0 := (prob_mono hlaw.nonneg hcover).trans (prob_or_le hlaw.nonneg A (fun W => B W ∨ C W))
  have h1 := prob_or_le hlaw.nonneg B C
  have h2 : prob μ B = prob μ A := Reduction.prob_bernMat_swap p A
  change prob μ NoThetaRankThree ≤ 2 * prob μ A + prob μ C
  change _ ≤ prob μ B + prob μ C at h1
  linarith

theorem uniformExp_rankThree_noTheta_of_wide
    (hwide : UniformExp (fun n p => prob (bernMat p (Fin (n - 1)) (Fin n))
      WideNoThetaDefect) (29 / 200)) :
    UniformExp (fun n p => prob (bernMat p (Fin n) (Fin n)) NoThetaRankThree) (73 / 1000) := by
  obtain ⟨ν, hν, hν1, hboth⟩ := exists_both_compressible_bound 3 (by norm_num)
  obtain ⟨δ, hδ, hδhalf, hboth⟩ := hboth ν hν le_rfl
  obtain ⟨NB, _, hboth⟩ := hboth δ hδ le_rfl
  have hinc := uniformExp_rankThree_noTheta_incompressible hδ hδhalf hν hν1 hwide
  have hcomp : UniformExp (fun n p => prob (bernMat p (Fin n) (Fin n))
      (HasBothCompressibleFrames 3 δ ν)) (1 / 25) := by
    refine ⟨1 / 200, 1, by norm_num, le_rfl, by norm_num, NB, ?_⟩
    intro n hn p hp
    have hpquarter : 1 / 4 ≤ p := by linarith [(abs_le.mp hp).1]
    have hpthree : p ≤ 3 / 4 := by linarith [(abs_le.mp hp).2]
    have hh0 : 0 ≤ max p (1 - p) := (show 0 ≤ p by linarith).trans (le_max_left _ _)
    have hhcap : max p (1 - p) ≤ (101 : ℝ) / 200 :=
      max_le (by linarith [(abs_le.mp hp).2]) (by linarith [(abs_le.mp hp).1])
    have hb := hboth n hn p hpquarter hpthree
    norm_num only [show 2 * 3 - 1 = 5 by decide] at hb
    rw [pow_mul] at hb
    have hbase : (max p (1 - p)) ^ 5 ≤ (1 : ℝ) / 25 :=
      (pow_le_pow_left₀ hh0 hhcap 5).trans (by norm_num)
    simpa only [one_mul] using hb.trans (pow_le_pow_left₀ (pow_nonneg hh0 _) hbase n)
  have htwice := uniformExp_add (by norm_num : (0 : ℝ) ≤ 73 / 1000)
    (by norm_num : (0 : ℝ) ≤ 73 / 1000) hinc hinc
  rw [max_self] at htwice
  have hsum := uniformExp_add (by norm_num : (0 : ℝ) ≤ 73 / 1000)
    (by norm_num : (0 : ℝ) ≤ 1 / 25) htwice hcomp
  norm_num only [show max ((73 : ℝ) / 1000) (1 / 25) = 73 / 1000 by norm_num] at hsum
  apply uniformExp_of_le (w₀ := 1 / 200) (N₀ := 0) (by norm_num) _ hsum
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  simpa only [two_mul] using prob_noTheta_rankThree_kernel_split (n := n) (δ := δ) (ν := ν) hp0 hp1

end
end NearFair.General
