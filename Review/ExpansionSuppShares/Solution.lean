module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Review.ExpansionSuppMoreProof.Growth
public import Review.ExpansionSuppMoreProof.Example

@[expose] public section

/-! # The share of a signed triple, and the example with three rows of length four

Two finite steps of the supplement to Paper 4. The limiting share of a signed triple, among
square sign matrices of corank two, increases with the bias of the signs. For three fair sign
rows of length four the listed planes cover every dependent matrix, but the rule which first
draws a witness still has distance 7/88 from the conditional law. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionSuppShares

open Module Finset
open scoped Classical

variable {m n : ℕ}

/-- With `u = exp(8t)` the number `q_c(t)` is `4 √u (u^2+3) / (3 (u+1)^2)`. -/
theorem substitution (t : ℝ) : threshold t = curve (Real.exp (8*t)) := by
  exact FiniteMath.Boundary.Expansion.SuppMore.substitution t

#print axioms substitution

/-- The derivative in u, with the sign of `(u-1)(u^2+6u-3)`, which is positive for `u > 1`. -/
theorem derivative {u : ℝ} (hu : 0 < u) :
    HasDerivAt curve (2 * ((u-1) * (u^2+6*u-3)) / (3 * √u * (u+1)^3)) u ∧
      (1 < u → 0 < (u-1) * (u^2+6*u-3)) := by
  exact FiniteMath.Boundary.Expansion.SuppMore.derivative hu

#print axioms derivative

/-- For fixed `q > 0` the share of a triple increases for `t ≥ 0`. -/
theorem growth {q : ℝ} (hq : 0 < q) : StrictMonoOn (share q) (Set.Ici 0) := by
  exact FiniteMath.Boundary.Expansion.SuppMore.growth hq

#print axioms growth

/-- At zero bias there is a tie for `q = 4/3`. The set of q for which a triple is more
probable is the interval from 0 to `q_c(t)`. It grows strictly with t. -/
theorem region : (∀ q, 0 < q → (share q 0 = 1/2 ↔ q = 4/3)) ∧
    (∀ t, {q | 0 < q ∧ 1/2 < share q t} = Set.Ioo 0 (threshold t)) ∧
    ∀ s t, 0 ≤ s → s < t →
      {q | 0 < q ∧ 1/2 < share q s} ⊂ {q | 0 < q ∧ 1/2 < share q t} := by
  exact FiniteMath.Boundary.Expansion.SuppMore.region

#print axioms region

/-- A plane contains at most four sign vectors. -/
theorem four (V : Submodule ℝ (Fin n → ℝ)) (hV : finrank ℝ V = 2) :
    {y | y ∈ V ∧ ∀ i, y i = 1 ∨ y i = -1}.ncard ≤ 4 := by
  exact FiniteMath.Boundary.Expansion.SuppMore.Example.four V hV

#print axioms four

/-- Three sign rows of any length are dependent only if two of them are equal up to sign. -/
theorem pair (x : Draw 3 n) (hx : ∀ i j, x i j ≠ 0) :
    (real x).rank ≤ 2 ↔ ∃ i k, i ≠ k ∧ Tied x i k := by
  exact FiniteMath.Boundary.Expansion.SuppMore.Example.pair x hx

#print axioms pair

/-- A signed triple of length four satisfies three witnesses. -/
theorem triple (x : Draw 3 4) (hx : ∀ i j, x i j ≠ 0) (h : ∀ i k, Tied x i k) :
    number (full 1 3 4) x = 3 := by
  exact FiniteMath.Boundary.Expansion.SuppMore.Example.triple x hx h

#print axioms triple

/-- The three-by-four example with fair signs. The union of the listed witnesses has
probability 11/32 and equals the event of rank at most two up to probability zero. The sum of
the witness masses is 3/8. The mixture has distance 7/88 from the conditional law. -/
theorem example_three_four :
    pr 0 0 (union (full 1 3 4)) = 11/32 ∧ pr 0 0 (tail 1 3 4) = 11/32 ∧
    pr 0 0 (tail 1 3 4 ∩ (union (full 1 3 4))ᶜ) = 0 ∧
    ∑ᶠ w ∈ full 1 3 4, weight 0 0 w = 3/8 ∧ ∑ᶠ H ∈ listed 3 1, mass 0 0 H ^ 4 = 3/8 ∧
    tv (given 0 0 (tail 1 3 4)) (mixture 0 0 (full 1 3 4)) = 7/88 := by
  exact ⟨FiniteMath.Boundary.Expansion.SuppMore.Example.pr_union, FiniteMath.Boundary.Expansion.SuppMore.Example.pr_tail, FiniteMath.Boundary.Expansion.SuppMore.Example.pr_missed, FiniteMath.Boundary.Expansion.SuppMore.Example.total', FiniteMath.Boundary.Expansion.SuppMore.Example.total_planes, FiniteMath.Boundary.Expansion.SuppMore.Example.distance⟩

#print axioms example_three_four

end FiniteMath.Verification.ExpansionSuppShares
