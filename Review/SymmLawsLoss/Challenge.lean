module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # The loss in the lower construction

Low rank at fixed edge density and prescribed entry counts, Proposition 3.2. Rank is the rank of
the real adjacency matrix, `M = n choose 2`, `d = n - t`. A bound `log₂ N ≥ E - L` is written
`2^(E-L) ≤ N`, so it includes `N > 0`. -/

noncomputable section
namespace FiniteMath.Verification.SymmLawsLoss
open Finset
open scoped Classical

/-- The real adjacency matrix. -/
def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if G.Adj i j then 1 else 0

/-- `N(n,m,= t)` when `exactRank` is true and `N(n,m,≤ t)` otherwise: the number of graphs on `n`
labelled vertices with `m` edges and this adjacency rank. -/
def count (n m t : ℕ) (exactRank : Bool) : ℕ :=
  {G : SimpleGraph (Fin n) | G.edgeSet.ncard = m ∧
    if exactRank then (adjacency G).rank = t else (adjacency G).rank ≤ t}.ncard

/-- `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

/-- `f = min(M, F(n,t))` with `M = n choose 2`. -/
def free (n t : ℕ) : ℝ := min ((n.choose 2 : ℕ):ℝ) (lead n t)

/-- Binary entropy in bits, with `0 log₂ 0 = 0`. -/
def H2 (p : ℝ) : ℝ := -(p * Real.logb 2 p) - (1-p) * Real.logb 2 (1-p)

/-- `E = f H₂(min(1/2, m/f, (M-m)/f))`. -/
def bits (n m t : ℕ) : ℝ :=
  free n t * H2 (min (1/2) (min (m / free n t) ((((n.choose 2 : ℕ):ℝ) - m) / free n t)))

/-- The general loss `O(n + d √n)`, the loss `O(n + d^(4/3))` for `m ≤ M - f/2`, the loss `O(n)`
for `m ≤ f/2`, and the loss `O_{η,τ}(n)` for `m ≤ M - f/2 - τ M`. The threshold `t₀` depends on
`η` alone. -/
theorem lower_loss (η : ℝ) (η0 : 0 < η) (η1 : η < 1/2) : ∃ (t₀ : ℕ) (C : ℝ),
    (∀ n m t : ℕ, t₀ ≤ t → t ≤ n → η ≤ m / ((n.choose 2 : ℕ):ℝ) → m / ((n.choose 2 : ℕ):ℝ) ≤ 1-η →
      (2:ℝ)^(bits n m t - C*(n + ((n:ℝ)-t)*Real.sqrt n)) ≤ count n m t true ∧
      ((m:ℝ) ≤ (n.choose 2 : ℕ) - free n t/2 →
        (2:ℝ)^(bits n m t - C*(n + ((n:ℝ)-t)^(4/3:ℝ))) ≤ count n m t true) ∧
      ((m:ℝ) ≤ free n t/2 → (2:ℝ)^(bits n m t - C*n) ≤ count n m t true)) ∧
    ∀ τ : ℝ, 0 < τ → ∃ C' : ℝ,
      ∀ n m t : ℕ, t₀ ≤ t → t ≤ n → η ≤ m / ((n.choose 2 : ℕ):ℝ) → m / ((n.choose 2 : ℕ):ℝ) ≤ 1-η →
        (m:ℝ) ≤ (n.choose 2 : ℕ) - free n t/2 - τ * (n.choose 2 : ℕ) →
        (2:ℝ)^(bits n m t - C'*n) ≤ count n m t true := by
  sorry

end FiniteMath.Verification.SymmLawsLoss
