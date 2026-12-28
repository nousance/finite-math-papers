module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Ordinal.Exponential

@[expose] public section

/-! # The order type of the densities of cube sections

The densities `a / 2^k` of the sizes `a` of sections of the binary cube by real linear `k`-planes,
together with zero, and the independence densities of graphs. Every set between the graph densities
with zero and the section densities, read from its largest element down, has the order type
`ω^ω + 1`. -/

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

/-- Lemma 12.1: a sum of at least one and at most `T` numbers `2^(-i)`, repetitions allowed, that is at
most one lies in `B_T`. The set `B_T` contains no infinite increasing sequence, and read from its
largest element down it has an order type `o ≤ ω^T`. -/
theorem weight_type (T : ℕ) (hT : 1 ≤ T) :
    (∀ E : List ℕ, 1 ≤ E.length → E.length ≤ T → (E.map ((1/2 : ℝ) ^ ·)).sum ≤ 1 →
      (E.map ((1/2 : ℝ) ^ ·)).sum ∈ fewOnes T) ∧
    (¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ fewOnes T) ∧
    ∃ o ≤ (ω ^ (T : Ordinal.{0}) : Ordinal.{0}), Nonempty (OrderDual (fewOnes T) ≃o Set.Iio o) := by
  sorry

/-- Theorem 1.5, first item: every `X` with `𝒢 ∪ {0} ⊆ X ⊆ 𝒮` contains no infinite increasing
sequence, and `X` read from its largest element down, the order dual of `X`, is isomorphic to the
ordinals below `ω^ω + 1`. -/
theorem order_type (X : Set ℝ) (hG : graphDensities ∪ {0} ⊆ X) (hS : X ⊆ sectionDensities) :
    (¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ X) ∧
    Nonempty (OrderDual X ≃o Set.Iio (ω ^ ω + 1 : Ordinal.{0})) := by
  sorry

end FiniteMath.Verification.CubeSectionOrderType
