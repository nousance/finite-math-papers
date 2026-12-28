module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! # Sections of the cube that no graph matches

The integers that occur as `|V ∩ {0,1}^n|` for real linear `V` of dimension `k`, in any
`ℝ^n`, are compared with the numbers of independent sets of graphs on `k` vertices, at
every density `α`. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionGap

open Finset Filter Module
open scoped Classical

/-- Sizes of sections by linear `k`-planes, in every ambient dimension. -/
def linearSizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- The same for affine planes `o + V`. An empty section has size zero. -/
def sizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (o : Fin n → ℝ),
    finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x - o ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- Numbers of independent sets, the empty set included, of graphs on `k` vertices. -/
def graphs (k : ℕ) : Set ℕ :=
  {q | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsIndepSet (S : Set (Fin k))}.ncard}

/-- The members of a set of sizes that are at least `α * 2^k`. -/
def tail (S : ℕ → Set ℕ) (k : ℕ) (α : ℝ) : Set ℕ := {q ∈ S k | α * 2^k ≤ (q:ℝ)}

/-- The sizes of density at least `α` that no graph on `k` vertices has. -/
def missed (k : ℕ) (α : ℝ) : Set ℕ := tail linearSizes k α \ tail graphs k α

/-- `f k` lies between two positive multiples of `k^e` for large `k`. -/
def HasOrder (e : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ k in atTop, (k+1)^e ≤ C*f k ∧ f k ≤ C*(k+1)^e

/-- The vectors of `W` with all coordinates `1` or `-1`. -/
def signVectors {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | x ∈ W ∧ ∀ i, x i = 1 ∨ x i = -1}

/-- Every coordinate agrees on `W`, up to sign, with one of the coordinates in `I`. -/
def Covers {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (I : Finset (Fin n)) : Prop :=
  ∀ j, ∃ i ∈ I, (∀ x ∈ W, x j = x i) ∨ ∀ x ∈ W, x j = -x i

/-- The coordinates in `I` take arbitrary values on `W`, and determine its elements. -/
def IsBasis {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) (I : Finset (Fin n)) : Prop :=
  ∀ y : I → ℝ, ∃! x, x ∈ W ∧ ∀ i : I, x i = y i

/-- Affine planes give the same positive sizes. -/
theorem affine (k : ℕ) : sizes k \ {0} = linearSizes k := by
  sorry

/-- Taking complements, `graphs k` is also the set of numbers of cliques. -/
theorem complement (k : ℕ) : graphs k =
    {q | ∃ G : SimpleGraph (Fin k), q = {S : Finset (Fin k) | G.IsClique (S : Set (Fin k))}.ncard} := by
  sorry

/-- Spaces in which more than five eighths of the sign patterns occur. The coordinates are
a basis up to sign, or there is one more, a signed sum of three of the basis. -/
theorem core {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (h : 5 * 2^finrank ℝ W < 8 * (signVectors W).ncard) :
    (∃ I, IsBasis W I ∧ Covers W I ∧ (signVectors W).ncard = 2^finrank ℝ W) ∨
    ∃ I j a b c, IsBasis W I ∧ j ∉ I ∧ Covers W (insert j I) ∧
      a ∈ I ∧ b ∈ I ∧ c ∈ I ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∃ e₁ e₂ e₃ : ℝ, (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧ (e₃ = 1 ∨ e₃ = -1) ∧
        ∀ x ∈ W, x j = e₁ * x a + e₂ * x b + e₃ * x c) ∧
      4 * (signVectors W).ncard = 3 * 2^finrank ℝ W := by
  sorry

/-- Groenland and Johnston, Theorem 1: the sizes above one half. -/
theorem above_half (k : ℕ) (hk : 6 ≤ k) : {q ∈ linearSizes k | 2^(k-1) < q} =
    {q | ∃ i < k, q = 2^(k-1) + 2^i} ∪ {35 * 2^(k-6)} := by
  sorry

/-- The last of these sizes belongs to no graph. -/
theorem thirty_five (k : ℕ) (hk : 6 ≤ k) : 35 * 2^(k-6) ∉ graphs k := by
  sorry

/-- Exact range of the section family above five sixteenths, with graph exclusion. -/
theorem five (k e : ℕ) :
    (5 * 2^(k-4) + 15 * 2^e ∈ linearSizes k ↔ e + 6 ≤ k) ∧
    (e + 6 ≤ k → 5 * 2^(k-4) + 15 * 2^e ∉ graphs k) := by
  sorry

/-- A finite lower bound for the number of missed sizes at every threshold up to 5/16. -/
theorem five_count (k : ℕ) (α : ℝ) (h : α ≤ 5/16) :
    k ≤ (missed k α).ncard + 5 := by
  sorry

/-- The number of sizes that graphs miss, for `2^(-d-1) < α ≤ 2^(-d)`. It has the full
order on three intervals, a smaller order for all other `α ≤ 1/2`, and is zero above
`35/64`. -/
theorem gap {d : ℕ} {α : ℝ} (lo : 1 < α * 2^(d+1)) (hi : α * 2^d ≤ 1) :
    (α ≤ 3/16 ∨ (1/4 < α ∧ α ≤ 5/16) ∨ (1/2 < α ∧ α ≤ 35/64) →
      HasOrder (2^d-1) fun k => (missed k α).ncard) ∧
    ((3/16 < α ∧ α ≤ 1/4) ∨ (5/16 < α ∧ α ≤ 1/2) →
      ∃ C : ℕ, ∀ᶠ k in atTop, (missed k α).ncard ≤ C * (k+1)^(2^d-2)) ∧
    (35/64 < α → ∀ k ≥ 6, missed k α = ∅) := by
  sorry

/-- Ten is the least ambient dimension for 127 points on a linear nine-plane.
No graph on nine vertices has this many independent sets. -/
theorem small (d : ℕ) :
    ((∃ V : Submodule ℝ (Fin d → ℝ), finrank ℝ V = 9 ∧
      127 = {x : Fin d → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard) ↔ 10 ≤ d) ∧
    127 ∉ graphs 9 := by
  sorry

/-- Every smaller count in the initial interval occurs, on nine vertices and below. -/
theorem initial :
    (∀ q : ℕ, 10 ≤ q → q ≤ 126 → q ∈ graphs 9) ∧
    (∀ k q : ℕ, k ≤ 8 → k + 1 ≤ q → 4 * q ≤ 2^k → q ∈ graphs k) := by
  sorry

end FiniteMath.Verification.CubeSectionGap
