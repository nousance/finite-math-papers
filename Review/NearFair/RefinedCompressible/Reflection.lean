module
public import Review.NearFair.RefinedCompressible.RectangularCover
@[expose] public section
namespace NearFair.RefinedCompressible
open Finset Tikhomirov FiniteMath.NearFair.Analytic
noncomputable section

theorem balancedCircuitOn_flip {k m n : ℕ} (e : Fin k ↪ Fin m)
    (σ : Fin k → Bool) (W : Fin m → Fin n → Bool) :
    BalancedCircuitOn e σ (flipMat (Fin m) (Fin n) W) ↔ BalancedCircuitOn e σ W := by
  unfold BalancedCircuitOn
  simp only [Pairless.signMatrixRect_flip, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib,
    neg_eq_zero]

theorem hasBalancedCircuit_flip {k m n : ℕ} (W : Fin m → Fin n → Bool) :
    HasBalancedCircuit k (flipMat (Fin m) (Fin n) W) ↔ HasBalancedCircuit k W := by
  simp only [HasBalancedCircuit, balancedCircuitOn_flip]

theorem circuitFreeRowDependence_flip {Q : Finset ℕ} {m n : ℕ}
    (W : Fin m → Fin n → Bool) :
    CircuitFreeRowDependence Q (flipMat (Fin m) (Fin n) W) ↔
      CircuitFreeRowDependence Q W := by
  have he (A : Fin m → Fin n → Bool) : CircuitFreeRowDependence Q A ↔
      Pairless.RowDependence A ∧ ∀ k ∈ Q, ¬HasBalancedCircuit k A := by
    simp only [CircuitFreeRowDependence, NoShortRows, Pairless.RowDependence, and_assoc]
  rw [he, he, Pairless.rowDependence_flip]
  simp only [hasBalancedCircuit_flip]

theorem prob_circuitFreeRowDependence_flip (p : ℝ) (Q : Finset ℕ) (m n : ℕ) :
    prob (bernMat p (Fin m) (Fin n)) (CircuitFreeRowDependence Q) =
      prob (bernMat (1 - p) (Fin m) (Fin n)) (CircuitFreeRowDependence Q) := by
  simpa only [circuitFreeRowDependence_flip] using
    prob_bernMat_flip p (CircuitFreeRowDependence Q (m := m) (n := n))

end
end NearFair.RefinedCompressible
