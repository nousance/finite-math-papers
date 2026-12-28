module

public import Review.ExpansionProof.SquareDefs
public import Review.ExpansionProof.Law

@[expose] public section

/-! # Signed pairs and their one-coordinate masses -/

noncomputable section
namespace FiniteMath.Boundary

/-- A specified pair can agree with either sign. The all-zero case is included. -/
def hasColPair {m l : ℕ} (x : Sample m l) : Prop :=
  ∃ i j, i ≠ j ∧ (vector (x i) = vector (x j) ∨ vector (x i) = -vector (x j))

def pairPlus (ρ δ : ℝ) : ℝ := ρ^2 + (pos ρ δ)^2 + (neg ρ δ)^2

def pairMinus (ρ δ : ℝ) : ℝ := ρ^2 + 2 * (pos ρ δ) * (neg ρ δ)

theorem pairPlus_eq (ρ δ : ℝ) :
    pairPlus ρ δ = ρ^2 + (1-ρ)^2 * (1/2 + 2*δ^2) := by
  unfold pairPlus pos neg
  ring

theorem pairMinus_eq (ρ δ : ℝ) :
    pairMinus ρ δ = ρ^2 + (1-ρ)^2 * (1/2 - 2*δ^2) := by
  unfold pairMinus pos neg
  ring

end FiniteMath.Boundary
end
