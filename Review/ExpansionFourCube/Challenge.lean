module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Module

namespace FourSignRows

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

def SignVector (x : Fin m → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1

def sectionOf (V : Space m) : Set (Fin m → ℝ) := {x | x ∈ V ∧ SignVector x}

/-- The sign section spans the four-dimensional space and contains
eight points. Every coordinate is active and no two agree up to sign. -/
def IsFourCore (V : Space m) : Prop :=
  finrank ℝ V = 4 ∧
  Submodule.span ℝ (sectionOf V) = V ∧ (sectionOf V).ncard = 8 ∧
  (∀ i, Pi.single i (1 : ℝ) ∉ V) ∧
  ∀ i j, ((∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j)) → i = j

def column (A : Fin 4 → Fin m → ℝ) (j : Fin m) : Fin 4 → ℝ := fun k => A k j

def DistinctPairs (A : Fin 4 → Fin m → ℝ) : Prop :=
  ∀ i j, (column A i = column A j ∨ column A i = -column A j) → i = j

/-- Product parity is unchanged by reversing all four signs. Every
antipodal pair of one parity occurs, together with at least one
column of the opposite parity. -/
def FullParity (A : Fin 4 → Fin m → ℝ) : Prop :=
  ∃ p : ℝ, (p = 1 ∨ p = -1) ∧
    (∀ u : Fin 4 → ℝ, SignVector u → (∏ k, u k) = p →
      ∃ j, column A j = u ∨ column A j = -u) ∧
    ∃ j, (∏ k, A k j) = -p

end FourSignRows

open FourSignRows

/-- Every reduced core with four free coordinates has a sign basis
whose columns meet the parity criterion, and every such basis gives
a reduced core. The only possible support sizes are five through eight. -/
theorem four_cube_core_iff :
    ∀ (m : ℕ) (V : Space m), IsFourCore V ↔
      5 ≤ m ∧ m ≤ 8 ∧
      ∃ A : Fin 4 → Fin m → ℝ, (∀ k, SignVector (A k)) ∧ LinearIndependent ℝ A ∧
        Submodule.span ℝ (Set.range A) = V ∧ DistinctPairs A ∧ FullParity A := by
  sorry

/-- The criterion applies to every four-row sign array. No rank
hypothesis on the rows is needed. -/
theorem four_cube_row_span_iff :
    ∀ (m : ℕ) (A : Fin 4 → Fin m → ℝ), (∀ k, SignVector (A k)) →
      (IsFourCore (Submodule.span ℝ (Set.range A)) ↔ DistinctPairs A ∧ FullParity A) := by
  sorry

end FiniteMath.Boundary.Verification
end
