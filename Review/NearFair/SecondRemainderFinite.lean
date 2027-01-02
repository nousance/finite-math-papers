module

public import Review.NearFair.SecondReduction

@[expose] public section

/-! # Finite probability decomposition outside the first two motif families -/

namespace NearFair
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

theorem prob_pairless_second_decomposition {m : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) (PairlessRankDefect 2) ≤
      prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) (CircuitFreeRankDefect 2 {4}) +
      2 * prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) TwoFourPairless +
      2 * prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
        (CircuitReduction 3 SecondRectangularEvent) := by
  let μ := bernMat p (Fin (m + 1)) (Fin (m + 1))
  let F := CircuitFreeRankDefect 2 {4} (m := m + 1) (n := m + 1)
  let A := TwoFourPairless (m := m + 1) (n := m + 1)
  let B := CircuitReduction 3 (SecondRectangularEvent (m := m) (n := m + 1))
  let AT := fun W : Fin (m + 1) → Fin (m + 1) → Bool => A (fun j i => W i j)
  let BT := fun W : Fin (m + 1) → Fin (m + 1) → Bool => B (fun j i => W i j)
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin (m + 1))
  have hcover := prob_mono hlaw.nonneg pairless_second_cover
  have h0 := prob_or_le hlaw.nonneg F (fun W => (A W ∨ B W) ∨ (AT W ∨ BT W))
  have h1 := prob_or_le hlaw.nonneg (fun W => A W ∨ B W) (fun W => AT W ∨ BT W)
  have h2 := prob_or_le hlaw.nonneg A B
  have h3 := prob_or_le hlaw.nonneg AT BT
  have h4 : prob μ AT = prob μ A := Reduction.prob_bernMat_swap p A
  have h5 : prob μ BT = prob μ B := Reduction.prob_bernMat_swap p B
  change prob μ (PairlessRankDefect 2) ≤ prob μ F + 2 * prob μ A + 2 * prob μ B
  change prob μ (PairlessRankDefect 2) ≤ prob μ (fun W => F W ∨ (A W ∨ B W) ∨ (AT W ∨ BT W)) at hcover
  change prob μ (fun W => F W ∨ (A W ∨ B W) ∨ (AT W ∨ BT W)) ≤ _ at h0
  linarith

theorem prob_second_remainder_decomposition {m : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
        (fun W => (signMatrixRect W).rank + 2 ≤ m + 1 ∧ ¬secondStructuredEvent (m + 1) W) ≤
      prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) (CircuitFreeRankDefect 2 {4}) +
      2 * prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) TwoFourPairless +
      2 * prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) (CircuitReduction 3 SecondRectangularEvent) +
      2 * prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) (PairReduction SecondRectangularEvent) := by
  let μ := bernMat p (Fin (m + 1)) (Fin (m + 1))
  let E := fun W => (signMatrixRect W).rank + 2 ≤ m + 1 ∧ ¬secondStructuredEvent (m + 1) W
  let P := PairlessRankDefect 2 (m := m + 1) (n := m + 1)
  let A := PairReduction (SecondRectangularEvent (m := m) (n := m + 1))
  let AT := fun W : Fin (m + 1) → Fin (m + 1) → Bool => A (fun j i => W i j)
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin (m + 1))
  have hcover := prob_mono hlaw.nonneg
    (fun W (hW : E W) => second_unstructured_cover W hW.1 hW.2)
  have h0 := prob_or_le hlaw.nonneg P (fun W => A W ∨ AT W)
  have h1 := prob_or_le hlaw.nonneg A AT
  have hswap : prob μ AT = prob μ A := Reduction.prob_bernMat_swap p A
  have hpairless := prob_pairless_second_decomposition (m := m) hp0 hp1
  change prob μ E ≤ prob μ (CircuitFreeRankDefect 2 {4}) +
    2 * prob μ TwoFourPairless + 2 * prob μ (CircuitReduction 3 SecondRectangularEvent) +
    2 * prob μ A
  change prob μ E ≤ prob μ (fun W => P W ∨ A W ∨ AT W) at hcover
  change prob μ (fun W => P W ∨ A W ∨ AT W) ≤ _ at h0
  change prob μ P ≤ _ at hpairless
  linarith

end
end NearFair
