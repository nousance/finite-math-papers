module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Ordinal.Exponential

@[expose] public section

/-! # The definitions of the statements on the order type

The definitions of the statement file `Review/CubeSectionOrderType/Challenge.lean`, with the same names
and the same text. The proof modules and the solution import them from here. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionOrderType

open Ordinal
open scoped Classical

/-- `S_k`: sizes of sections by linear `k`-planes, in every ambient dimension. -/
def linearSizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    Module.finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- `Γ(k)`: numbers of independent sets, the empty set included, of graphs on `k` vertices. -/
def graphs (k : ℕ) : Set ℕ :=
  {q | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard}

/-- `𝒮`: the densities `a / 2^k` with `k ≥ 1` and `a ∈ S_k`, together with zero. -/
def sectionDensities : Set ℝ :=
  {y | ∃ k, 1 ≤ k ∧ ∃ a ∈ linearSizes k, y = a / 2^k} ∪ {0}

/-- `𝒢`: the independence densities `a / 2^k` of graphs on `k` vertices, `a ∈ Γ(k)`. -/
def graphDensities : Set ℝ :=
  {y | ∃ k, ∃ a ∈ graphs k, y = a / 2^k}

/-- `B_T`: the numbers in `(0,1]` whose binary expansion is finite and has at most `T` ones, at the
places `i ∈ S` with the values `2^(-i)`. -/
def fewOnes (T : ℕ) : Set ℝ :=
  {y | 0 < y ∧ y ≤ 1 ∧ ∃ S : Finset ℕ, S.card ≤ T ∧ y = ∑ i ∈ S, (1/2 : ℝ)^i}

end FiniteMath.Verification.CubeSectionOrderType
