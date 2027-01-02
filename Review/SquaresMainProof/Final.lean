module

public import Review.SquaresMainProof.Core
public import Review.SquaresRouteProof.Selection
public import Review.SquaresPriorProof.Assembly
public import Review.SquaresRangeProof.Range

@[expose] public section

/-! # The main theorem -/

noncomputable section
namespace SquaresCt
open Finset MarginCost MarginLowRank MarginGood MarginGain MarginMatch
open scoped Classical

lemma sel_all {ν : ℝ} (hν : 0 < ν) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 2) : SelRare η (ν / 16) := by
  obtain ⟨c, c0, n₀, H⟩ := SquaresRt.sel_rare (ε := min (ν / 16) 1) hη hη1 (by positivity) (min_le_right _ _)
  refine ⟨c, c0, n₀, fun n hn p p1 p2 a ha => ?_⟩
  refine le_trans (MarginPairs.pr_mono fun X _ hX => ⟨hX.1, fun h => hX.2 ?_⟩) (H n hn p p1 p2 a ha)
  intro u hu i j ij
  obtain ⟨k, k1, k2, k3⟩ := h u hu i j ij
  exact ⟨k, k1, k2, k3.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))⟩

theorem core_negligible {ν : ℝ} (hν : 0 < ν) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, 0 < p → p < 1 → ν ≤ mu p - Real.binEntropy p → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (Core p) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := core_rare hν (sel_all hν)

/-- The surplus keeps the density away from 0 and 1. -/
lemma inside {ν p : ℝ} (p0 : 0 < p) (p1 : p < 1) (h : ν ≤ mu p - Real.binEntropy p) : min (ν / 4) (1 / 2) ≤ p ∧ p ≤ 1 - min (ν / 4) (1 / 2) := by
  have l3 : Real.log 3 < 6 / 5 := by
    have : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h1 := Real.log_two_lt_d9
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  have l3' : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have H0 : 0 ≤ Real.binEntropy p := Real.binEntropy_nonneg p0.le p1.le
  have q0 : 0 < p * (1 - p) := mul_pos p0 (by linarith)
  have big : ν ≤ 4 * (p * (1 - p)) := by
    have : mu p ≤ 4 * (p * (1 - p)) := by unfold mu; nlinarith
    linarith
  have m := min_le_left (ν / 4) (1 / 2 : ℝ)
  constructor <;> nlinarith

theorem main_no_link {ν : ℝ} (hν : 0 < ν) :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, 0 < p → p < 1 → ν ≤ mu p - Real.binEntropy p → ∀ a : ℕ, (a : ℝ) = p * n →
      prob n a (fun X => 1 ≤ defi X ∧ ¬ HasLink X) ≤ Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨c₁, c1, n₁, H1⟩ := core_negligible hν
  obtain ⟨c, c0, n₂, H2⟩ := no_link_bound (η := min (ν / 4) (1 / 2)) (by positivity) (min_le_right _ _) c1
  refine ⟨c, c0, max n₁ n₂, fun n hn p p0 p1 h a ha => ?_⟩
  obtain ⟨h1, h2⟩ := inside p0 p1 h
  exact H2 n (by omega) p h1 h2 a ha (H1 n (by omega) p p0 p1 h a ha)

theorem main_answer (cgm : MarginPairs.DenseEnumeration) {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, 0 < p → p < 1 → ν ≤ mu p - Real.binEntropy p → ∀ a : ℕ, (a : ℝ) = p * n →
      |prob n a (fun X => 1 ≤ defi X) / lead n a - 1| ≤ δ ∧ |prob n a (fun X => defi X = 1) / lead n a - 1| ≤ δ := by
  obtain ⟨c₁, c1, n₁, H1⟩ := core_negligible hν
  obtain ⟨n₂, H2⟩ := answer_bound cgm (η := min (ν / 4) (1 / 2)) (by positivity) (min_le_right _ _) hδ c1
  refine ⟨max n₁ n₂, fun n hn p p0 p1 h a ha => ?_⟩
  obtain ⟨h1, h2⟩ := inside p0 p1 h
  exact H2 n (by omega) p h1 h2 a ha (H1 n (by omega) p p0 p1 h a ha)

/-- A common surplus on the interval. -/
lemma surplus : ∃ ν > (0 : ℝ), ∀ p : ℝ, 1 / 6 ≤ p → p ≤ 5 / 6 → ν ≤ mu p - Real.binEntropy p := by
  obtain ⟨x, -, -, c, h⟩ := SquaresRg.positive_min
  refine ⟨_, c, fun p a b => (h p a b).trans (le_of_eq ?_)⟩
  rw [SquaresRg.gap_eq]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold mu Real.negMulLog; ring

end SquaresCt
