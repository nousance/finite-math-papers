module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Three assertions inside the proofs

From The second term in the singularity probability of a random sign matrix: squares of rank at
most n − 2 have upper base at most 1/4, the part of the mean number of sign vectors in the span
that comes from dependent rows has upper base at most 1/2, and the error in Theorem "extra
vertices" is exponentially small relative to the expected number of successful triples.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionSecondSteps

open Filter Finset Topology
open scoped Classical

variable {n r : ℕ}

/-- The values of the three letters. -/
def letter : Fin 3 → ℤ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The rank over the real numbers. -/
def realRank (A : Fin r → Fin n → ℤ) : ℕ :=
  (Matrix.of fun i j => (A i j : ℝ) : Matrix (Fin r) (Fin n) ℝ).rank

/-- The number of all sign vectors in the real span of the rows. A true bit denotes +1. -/
def vertices (A : Fin r → Fin n → ℤ) : ℕ :=
  (univ.filter fun b : Fin n → Bool =>
    (fun j => if b j then (1:ℝ) else -1) ∈
      Submodule.span ℝ (Set.range fun i j => (A i j : ℝ))).card

/-- The probability of an event for r independent rows of length n. -/
def probability (r n : ℕ) (ρ δ : ℝ) (E : (Fin r → Fin n → ℤ) → Prop) : ℝ :=
  ∑ X : Fin r → Fin n → Fin 3, if E (fun i j => letter (X i j)) then
    ∏ i, ∏ j, entry ρ δ (X i j) else 0

/-- The mean of a function of r independent rows of length n. -/
def mean (r n : ℕ) (ρ δ : ℝ) (f : (Fin r → Fin n → ℤ) → ℕ) : ℝ :=
  ∑ X : Fin r → Fin n → Fin 3, (f fun i j => letter (X i j)) * ∏ i, ∏ j, entry ρ δ (X i j)

/-- Rank at most n − 2 in a square, for every base c above 1/4. -/
theorem corank_two {ρ δ : ℕ → ℝ} {T : ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) {c : ℝ} (hc : 1/4 < c) :
    ∀ᶠ n : ℕ in atTop, probability n n (ρ n) (δ n) (fun A => realRank A + 2 ≤ n) ≤ c^n := by
  sorry

/-- The part of the mean from n − 1 dependent rows, for every base c above 1/2. -/
theorem deficient_mean {ρ δ : ℕ → ℝ} {T : ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) {c : ℝ} (hc : 1/2 < c) :
    ∀ᶠ n : ℕ in atTop, mean (n-1) n (ρ n) (δ n)
      (fun A => if realRank A < n-1 then vertices A else 0) ≤ c^n := by
  sorry

/-- An extra vertex: a sign vector in the real span of the rows that differs from every row and
its negative. -/
def Extra (A : Fin r → Fin n → ℤ) (v : Fin n → ℤ) : Prop :=
  (∀ j, v j = 1 ∨ v j = -1) ∧
    (fun j => (v j : ℝ)) ∈ Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) ∧
    ∀ i, v ≠ A i ∧ v ≠ -A i

/-- The probability of an event for r independent uniform sign vectors. -/
def fair (r n : ℕ) (E : (Fin r → Fin n → ℤ) → Prop) : ℝ :=
  ((univ.filter fun x : Fin r → Fin n → Bool =>
    E fun i j => if x i j then 1 else -1).card : ℝ) / 2^(r*n)

/-- The relative error for fair signs, uniformly in 3 ≤ r < n. -/
theorem extra_relative : ∃ C ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ r, 3 ≤ r → r < n →
    |fair r n (fun A => ∃ v, Extra A v) - 4 * r.choose 3 * (3/4)^n| ≤
      C * ε^n * (4 * r.choose 3 * (3/4)^n) := by
  sorry

end FiniteMath.Verification.ExpansionSecondSteps
end
