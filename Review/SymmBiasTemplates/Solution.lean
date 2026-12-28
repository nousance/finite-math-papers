module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmBiasTemplateProof.Templates

@[expose] public section

/-! # Comparison of two dense hollow templates

Paper 11, Proposition 8.2, for hollow symmetric Bernoulli matrices with `1/2 < p < 1`. The
vertices are assigned to the parts in one fixed way for each `h`. -/

noncomputable section
namespace FiniteMath.Verification.SymmBiasTemplates
open Finset
open scoped Classical

/-- The law of independent bits, one with probability `p`. -/
def bits (n : ℕ) (p : ℝ) : Fin n → Fin n → Bool → ℝ := fun _ _ b => if b then p else 1 - p

/-- The probability of an event for independent bits at all positions. Only the bits above the
diagonal are read below. -/
def prob {n : ℕ} (w : Fin n → Fin n → Bool → ℝ) (S : (Fin n → Fin n → Bool) → Prop) : ℝ :=
  ∑ ω ∈ univ.filter S, ∏ i, ∏ j, w i j (ω i j)

/-- The symmetric 0/1 matrix with zero diagonal read from bits above the diagonal. -/
def hollow {n : ℕ} (ω : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (i < j ∧ ω i j = true) ∨ (j < i ∧ ω j i = true) then 1 else 0

/-- The vertices from `a` on are dealt in turn to `h` parts, so the parts are balanced. -/
def part (a h i : ℕ) : ℕ := (i - a) % h

/-- First template: the first `a` vertices have a free induced graph and are joined completely to
the others, which carry the fixed balanced complete `h`-partite graph. -/
def twEvent (n a h : ℕ) (ω : Fin n → Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i < j → a ≤ (j:ℕ) →
    ω i j = decide ((i:ℕ) < a ∨ part a h i ≠ part a h j)

/-- Second template: the edges at the first `a` vertices are free, the other vertices carry the
fixed balanced complete `h`-partite graph. -/
def indEvent (n a h : ℕ) (ω : Fin n → Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i < j → a ≤ (i:ℕ) → ω i j = decide (part a h i ≠ part a h j)

/-- `I` is the smallest negative logarithm of the probability of the first event, with
`a = t - h`, over `1 ≤ h ≤ t`. -/
def IsTw (p : ℝ) (n t : ℕ) (I : ℝ) : Prop :=
  (∃ h : ℕ, 1 ≤ h ∧ h ≤ t ∧ -Real.logb 2 (prob (bits n p) (twEvent n (t-h) h)) = I) ∧
    ∀ h : ℕ, 1 ≤ h → h ≤ t → I ≤ -Real.logb 2 (prob (bits n p) (twEvent n (t-h) h))

/-- The same for the second event, with `a = ⌊(t-h)/2⌋`. -/
def IsInd (p : ℝ) (n t : ℕ) (I : ℝ) : Prop :=
  (∃ h : ℕ, 1 ≤ h ∧ h ≤ t ∧ -Real.logb 2 (prob (bits n p) (indEvent n ((t-h)/2) h)) = I) ∧
    ∀ h : ℕ, 1 ≤ h → h ≤ t → I ≤ -Real.logb 2 (prob (bits n p) (indEvent n ((t-h)/2) h))

/-- `c_p`, with `L = log₂ (1/p)` and `D = log₂ (p/(1-p))`. -/
def cp (p : ℝ) : ℝ :=
  2*((3/5:ℝ)^(3/2:ℝ) - 1/5*√(8/5)) * √(Real.logb 2 (p/(1-p)) / Real.logb 2 (1/p))

/-- Both events force rank at most `t`. -/
theorem rank_forced (n t h : ℕ) (h1 : 1 ≤ h) (h2 : h ≤ t) (ω : Fin n → Fin n → Bool) :
    (twEvent n (t-h) h ω → (hollow ω).rank ≤ t) ∧
      (indEvent n ((t-h)/2) h ω → (hollow ω).rank ≤ t) := by
  exact FiniteMath.SymmBias.rank_forced n t h h1 h2 ω

/-- The two optimised costs near `ρ = t/n = 4/5`, with `M = n(n-1)/2`. -/
theorem optimised_costs (p : ℝ) (hp : 1/2 < p) (hp1 : p < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, ∀ (n t : ℕ) (I J : ℝ), 1 ≤ n → |(t:ℝ)/n - 4/5| ≤ δ →
      IsTw p n t I → IsInd p n t J →
      |I - (Real.logb 2 (1/p) * (n*(n-1)/2 - (t:ℝ)^2/2) + (n:ℝ)^(3/2:ℝ) * (1-(t:ℝ)/n) *
        √(2 * Real.logb 2 (1/p) * (t/n) * Real.logb 2 (p/(1-p))))| ≤ K*n ∧
      |J - (Real.logb 2 (1/p) * (n*(n-1)/2 - n*t/2 + (t:ℝ)^2/8) + (n:ℝ)^(3/2:ℝ) *
        (1-(t:ℝ)/n/2)^(3/2:ℝ) * √(Real.logb 2 (1/p) * Real.logb 2 (p/(1-p))))| ≤ K*n := by
  exact FiniteMath.SymmBias.optimised_costs p hp hp1

/-- If `t = 4n/5 - u √n` with `u` bounded, the difference is `(L/2) n^(3/2) (u - c_p) + O(n)`. -/
theorem displacement (p : ℝ) (hp : 1/2 < p) (hp1 : p < 1) (U : ℝ) : ∃ K : ℝ, ∃ n₀ : ℕ,
    ∀ (n t : ℕ) (u I J : ℝ), n₀ ≤ n → |u| ≤ U → (t:ℝ) = 4*n/5 - u*√n →
      IsTw p n t I → IsInd p n t J →
      |I - J - Real.logb 2 (1/p) / 2 * (n:ℝ)^(3/2:ℝ) * (u - cp p)| ≤ K*n := by
  exact FiniteMath.SymmBias.displacement p hp hp1 U

/-- In a fixed neighbourhood of `t/n = 4/5` the two optimised bounds change order only for
`t = 4n/5 - c_p √n + O(1)`. -/
theorem one_crossing (p : ℝ) (hp : 1/2 < p) (hp1 : p < 1) : ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, ∃ n₀ : ℕ,
    ∀ (n t : ℕ) (I J : ℝ), n₀ ≤ n → |(t:ℝ)/n - 4/5| ≤ δ → IsTw p n t I → IsInd p n t J →
      ((t:ℝ) < 4*n/5 - cp p*√n - K → J < I) ∧ (4*n/5 - cp p*√n + K < t → I < J) := by
  exact FiniteMath.SymmBias.template_crossing p hp hp1

end FiniteMath.Verification.SymmBiasTemplates
