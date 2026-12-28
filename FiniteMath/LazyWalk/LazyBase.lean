module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Fair signs and the lazy return law

A fair bit represents -1 or +1. A lazy step either stays put or
uses one of these two signs. The mass functions are finite real sums.
The comparison is required for every right hand side and admits a
lower cutoff on the rank of the rational matrix.
-/

noncomputable section
namespace LazyWalk

open Finset
open scoped Classical BigOperators

abbrev Bit := ZMod 2
abbrev Step := Option Bit

def sign (x : Bit) : ℤ := 2 * (x.val : ℤ) - 1

def jump : Step → ℤ
  | none => 0
  | some x => sign x

def weight (p : ℝ) : Step → ℝ
  | none => 1 - 2 * p
  | some _ => p

variable {I N : Type} [Fintype I]

def signMass (A : Matrix N I ℚ) (b : N → ℚ) : ℝ :=
  (∑ x : I → Bit, if A.mulVec (fun i => (sign (x i) : ℚ)) = b then (1 : ℝ) else 0) /
    2 ^ Fintype.card I

def lazyMass (p : ℝ) (A : Matrix N I ℚ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if A.mulVec (fun i => (jump (y i) : ℚ)) = 0 then 1 else 0)

def Admits (p γ : ℝ) (k₀ : ℕ) : Prop :=
  0 ≤ γ ∧ ∀ {I N : Type} [Fintype I] [Fintype N] (A : Matrix N I ℚ) (b : N → ℚ),
    k₀ ≤ A.rank → signMass A b ≤ γ ^ A.rank * lazyMass p A

end LazyWalk
