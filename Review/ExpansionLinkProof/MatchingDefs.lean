module

public import Review.ExpansionLinkProof.Blocks
public import Mathlib.RingTheory.Polynomial.Pochhammer

@[expose] public section

/-! # Counting maximal sign sections by their support

A space of allowed columns is maximal at codimension `k` when it contains `2^(m-k)` sign vectors.
Two labels share a block when their coordinates are equal or opposite on the whole space. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkMatching

open Finset Module
open scoped Classical

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

def Maximal (k : ℕ) (V : Space m) : Prop :=
  finrank ℝ V + k = m ∧ (univ.filter fun y : Fin m → Bool => signs y ∈ V).card = 2^(m-k)

def Same (V : Space m) (i j : Fin m) : Prop := (∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j)

/-- A label is active when its coordinate vector lies outside `V`. -/
def support (V : Space m) : ℕ := (univ.filter fun i => Pi.single i (1:ℝ) ∉ V).card

/-- A signed matching: the nonsingleton blocks are `k` disjoint pairs. -/
def Matching (k : ℕ) (V : Space m) : Prop :=
  Maximal k V ∧
    ∃ e : Fin k × Bool ↪ Fin m, ∀ i j, i ≠ j → (Same V i j ↔ ∃ a b, i = e (a, b) ∧ j = e (a, !b))

/-- The nonsingleton blocks are one triple and `k-2` pairs, all disjoint. -/
def TripleAndPairs (k : ℕ) (V : Space m) : Prop :=
  Maximal k V ∧
    ∃ (t : Fin 3 ↪ Fin m) (e : Fin (k-2) × Bool ↪ Fin m), (∀ u z, t u ≠ e z) ∧
      ∀ i j, i ≠ j → (Same V i j ↔
        ((∃ u, i = t u) ∧ ∃ u, j = t u) ∨ ∃ a b, i = e (a, b) ∧ j = e (a, !b))

end FiniteMath.Verification.ExpansionLinkMatching
end
