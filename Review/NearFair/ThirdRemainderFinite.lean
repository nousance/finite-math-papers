module

public import Review.NearFair.ThirdReduction

@[expose] public section

namespace NearFair
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

theorem prob_third_row_obstruction_le {m n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernMat p (Fin (m + 1)) (Fin n)) ThirdRowObstruction ≤
      prob (bernMat p (Fin (m + 1)) (Fin n)) FourFourOffTheta +
      prob (bernMat p (Fin (m + 1)) (Fin n)) FourSixPairless +
      prob (bernMat p (Fin (m + 1)) (Fin n)) SixSixNoFour +
      prob (bernMat p (Fin (m + 1)) (Fin n)) (CircuitReduction 3 ThirdRectangularEvent) +
      prob (bernMat p (Fin (m + 1)) (Fin n)) (CircuitReduction 5 ThirdRectangularEvent) := by
  let μ := bernMat p (Fin (m + 1)) (Fin n)
  let A := FourFourOffTheta (m := m + 1) (n := n)
  let B := FourSixPairless (m := m + 1) (n := n)
  let C := SixSixNoFour (m := m + 1) (n := n)
  let D := CircuitReduction 3 (ThirdRectangularEvent (m := m) (n := n))
  let E := CircuitReduction 5 (ThirdRectangularEvent (m := m) (n := n))
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin n)
  have h0 := prob_or_le hlaw.nonneg A (fun W => B W ∨ C W ∨ D W ∨ E W)
  have h1 := prob_or_le hlaw.nonneg B (fun W => C W ∨ D W ∨ E W)
  have h2 := prob_or_le hlaw.nonneg C (fun W => D W ∨ E W)
  have h3 := prob_or_le hlaw.nonneg D E
  change prob μ (fun W => A W ∨ B W ∨ C W ∨ D W ∨ E W) ≤
    prob μ A + prob μ B + prob μ C + prob μ D + prob μ E
  linarith

theorem prob_third_remainder_decomposition {m : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    prob (bernMat p (Fin (m + 1)) (Fin (m + 1)))
        (fun W => (signMatrixRect W).rank + 2 ≤ m + 1 ∧ ¬thirdStructuredEvent (m + 1) W) ≤
      prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) (CircuitFreeRankDefect 2 {4, 6}) +
      2 * prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) FourFourOffTheta +
      2 * prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) FourSixPairless +
      2 * prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) SixSixNoFour +
      2 * prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) (CircuitReduction 3 ThirdRectangularEvent) +
      2 * prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) (CircuitReduction 5 ThirdRectangularEvent) +
      2 * prob (bernMat p (Fin (m + 1)) (Fin (m + 1))) (PairReduction ThirdRectangularEvent) := by
  let μ := bernMat p (Fin (m + 1)) (Fin (m + 1))
  let E := fun W => (signMatrixRect W).rank + 2 ≤ m + 1 ∧ ¬thirdStructuredEvent (m + 1) W
  let F := CircuitFreeRankDefect 2 {4, 6} (m := m + 1) (n := m + 1)
  let A := ThirdRowObstruction (m := m) (n := m + 1)
  let P := PairReduction (ThirdRectangularEvent (m := m) (n := m + 1))
  let AT := fun W : Fin (m + 1) → Fin (m + 1) → Bool => A (fun j i => W i j)
  let PT := fun W : Fin (m + 1) → Fin (m + 1) → Bool => P (fun j i => W i j)
  have hlaw := isLaw_bernMat hp0 hp1 (Fin (m + 1)) (Fin (m + 1))
  have hcover := prob_mono hlaw.nonneg
    (fun W (hW : E W) => third_unstructured_cover W hW.1 hW.2)
  have h0 := prob_or_le hlaw.nonneg F (fun W => A W ∨ AT W ∨ P W ∨ PT W)
  have h1 := prob_or_le hlaw.nonneg A (fun W => AT W ∨ P W ∨ PT W)
  have h2 := prob_or_le hlaw.nonneg AT (fun W => P W ∨ PT W)
  have h3 := prob_or_le hlaw.nonneg P PT
  have hAT : prob μ AT = prob μ A := Reduction.prob_bernMat_swap p A
  have hPT : prob μ PT = prob μ P := Reduction.prob_bernMat_swap p P
  have hb := prob_third_row_obstruction_le (m := m) (n := m + 1) hp0 hp1
  change prob μ E ≤ prob μ (fun W => F W ∨ A W ∨ AT W ∨ P W ∨ PT W) at hcover
  change prob μ A ≤ _ at hb
  change prob μ E ≤ prob μ F + _ + _ + _ + _ + _ + 2 * prob μ P
  linarith

end
end NearFair
