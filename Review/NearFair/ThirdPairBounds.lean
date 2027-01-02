module

public import Review.NearFair.ThirdRemainder
public import Review.NearFair.Analytic.BalancedPairProbability

@[expose] public section

namespace NearFair
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

/-- The actual circuit-pair bounds, with every finite-cube input proved. -/
theorem thirdPairProbabilityBounds : ThirdPairProbabilityBounds := by
  intro m n _hm p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hph : p ≤ (501 : ℝ) / 1000 := by linarith [(abs_le.mp hp).2]
  have hqh : 1 - p ≤ (501 : ℝ) / 1000 := by linarith [(abs_le.mp hp).1]
  have hlaw := isLaw_bernMat hp0 hp1 (Fin m) (Fin n)
  refine ⟨?_, ?_, ?_⟩
  · apply prob_circuitPair_union hp0 hp1 (by norm_num : (0 : ℝ) ≤ 18 / 125)
      (fun W => NoProportionalRows (signMatrixRect W) ∧ NoThetaRows W)
    intro a b σ τ hab
    have hc := four_four_noTheta_probability (n := n) hp0 hp1 hph hqh a b σ τ hab
    have ht := prob_mono hlaw.nonneg
      (fun W (hW : (NoProportionalRows (signMatrixRect W) ∧ NoThetaRows W) ∧
        BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W) =>
          show BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W ∧
            NoProportionalRows (signMatrixRect W) ∧ NoThetaRows W from
              ⟨hW.2.1, hW.2.2, hW.1⟩)
    exact (ht.trans hc).trans (pow_le_pow_left₀ (by positivity) (by norm_num) n)
  · apply prob_circuitPair_union hp0 hp1 (by norm_num : (0 : ℝ) ≤ 18 / 125)
      (fun W => NoProportionalRows (signMatrixRect W))
    intro a b σ τ _hab
    have hc := four_six_pairless_probability (n := n) hp0 hp1 hph hqh a b σ τ
    have ht := prob_mono hlaw.nonneg
      (fun W (hW : NoProportionalRows (signMatrixRect W) ∧
        BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W) =>
          show BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W ∧
            NoProportionalRows (signMatrixRect W) from ⟨hW.2.1, hW.2.2, hW.1⟩)
    exact (ht.trans hc).trans (pow_le_pow_left₀ (by positivity) (by norm_num) n)
  · apply prob_circuitPair_union hp0 hp1 (by norm_num : (0 : ℝ) ≤ 18 / 125)
      (fun W => NoProportionalRows (signMatrixRect W) ∧ ¬HasBalancedCircuit 4 W)
    intro a b σ τ hab
    have hc := six_six_pairless_probability (n := n) hp0 hp1 hph hqh a b σ τ hab
    have ht := prob_mono hlaw.nonneg
      (fun W (hW : (NoProportionalRows (signMatrixRect W) ∧ ¬HasBalancedCircuit 4 W) ∧
        BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W) =>
          show BalancedCircuitOn a σ W ∧ BalancedCircuitOn b τ W ∧
            NoProportionalRows (signMatrixRect W) from ⟨hW.2.1, hW.2.2, hW.1.1⟩)
    exact (ht.trans hc).trans (pow_le_pow_left₀ (by positivity) (by norm_num) n)

end
end NearFair
