module

public import Review.ExpansionProof.CubeDefs
public import Review.ExpansionProof.PairFormulaDefs

@[expose] public section

/-! # Exponential bounds for cube sections, indexed by the number of rows -/

noncomputable section
namespace FiniteMath.Boundary
open Filter

/-- Corollary 10 with `m` rows in ambient dimension `m+1`. Both errors
share a strict base. -/
def CubeGap : Prop :=
  ∀ T : ℝ, 0 ≤ T →
  ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1 ∧
  ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (m : ℝ) * δ^2 ≤ T →
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m+1) => cubeS x ≠ cubeX x) ≤ c^m ∧
    |cubeMean ρ δ m -
      (2 * (m : ℝ) * (1-ρ)^(m+1) +
        2^m * (Nat.choose (m+1) 2 : ℝ) * (pairPlus ρ δ ^ m + pairMinus ρ δ ^ m))| ≤ c^m

/-- At fair signs, twice the number of rows is typical but the mean is quadratic. -/
def FairCubeGap : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧
  ∀ᶠ m : ℕ in atTop,
    prob 0 (1/2) (1/2) (fun x : Sample m (m+1) => cubeS x ≠ 2*m) ≤ c^m ∧
    |cubeMean 0 0 m - (m : ℝ) * (m+3)| ≤ c^m

end FiniteMath.Boundary
end
