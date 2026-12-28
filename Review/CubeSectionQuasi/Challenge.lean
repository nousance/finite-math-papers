module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! # The numbers of dense sections of the cube are eventually quasi-polynomials

For fixed `α` the theorems count the integers at least `α * 2^k` that occur as
`|V ∩ {0,1}^n|` for real linear `V` of dimension `k`, and those that occur as numbers of
independent sets of graphs on `k` vertices. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionQuasi

open Filter Module Polynomial

/-- Sizes of sections by linear `k`-planes, in every ambient dimension. -/
def linearSizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- Numbers of independent sets, the empty set included, of graphs on `k` vertices. -/
def graphs (k : ℕ) : Set ℕ :=
  {q | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard}

/-- The members of a set of sizes that are at least `α * 2^k`. -/
def tail (S : ℕ → Set ℕ) (k : ℕ) (α : ℝ) : Set ℕ := {q ∈ S k | α * 2^k ≤ (q:ℝ)}

/-- For large `k` the value `g k` is given by one polynomial on each residue class modulo
`P`. All these polynomials have degree `e` and the same positive leading coefficient. -/
def QuasiPolynomial (e : ℕ) (g : ℕ → ℕ) : Prop :=
  ∃ P : ℕ, 0 < P ∧ ∃ (f : ℕ → ℚ[X]) (c : ℚ), 0 < c ∧
    (∀ r < P, (f r).natDegree = e ∧ (f r).leadingCoeff = c) ∧
    ∀ᶠ k : ℕ in atTop, (g k : ℚ) = (f (k % P)).eval (k:ℚ)

variable {d : ℕ} {α : ℝ}

/-- All sections, for `2^(-d-1) < α ≤ 2^(-d)`. -/
theorem sections (lo : 1 < α * 2^(d+1)) (hi : α * 2^d ≤ 1) :
    QuasiPolynomial (2^d-1) fun k => (tail linearSizes k α).ncard := by
  sorry

/-- The same for graphs. -/
theorem independent_sets (lo : 1 < α * 2^(d+1)) (hi : α * 2^d ≤ 1) :
    QuasiPolynomial (2^d-1) fun k => (tail graphs k α).ncard := by
  sorry

end FiniteMath.Verification.CubeSectionQuasi
