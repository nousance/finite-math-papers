module

public import Review.ExpansionProof.Model

@[expose] public section

/-! # Pair-free samples and the square singularity estimate -/

namespace FiniteMath.Boundary
open Filter

variable {m l : ℕ}

/-- Exclude zero columns and agreement up to sign between distinct columns. -/
def colsPairFree (x : Sample m l) : Prop :=
  (∀ i, vector (x i) ≠ 0) ∧
    ∀ i j, i ≠ j → vector (x i) ≠ vector (x j) ∧ vector (x i) ≠ -vector (x j)

/-- Apply the same test to the columns and to the rows. -/
def pairFree (x : Sample m l) : Prop :=
  colsPairFree x ∧ colsPairFree (m := l) (l := m) (fun i j => x j i)

/-- A positive uniform density window and a strict exponential base for the
pair-free singular part. All constants precede the dimension and the law. -/
def SquareGap : Prop :=
  ∀ T : ℝ, 0 ≤ T →
  ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ c < 1/2 ∧
  ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (n : ℝ) * δ^2 ≤ T →
    prob ρ (pos ρ δ) (neg ρ δ)
      (fun x : Sample n n => ¬ full (mat x) ∧ pairFree x) ≤ c ^ n

end FiniteMath.Boundary
