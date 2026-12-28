module

public import FiniteMath.LazyWalkMerge.LazyMerge

@[expose] public section

/-!
# Two copies of a conditioned sign pattern

A mask records the pointwise product of two sign patterns. It is indexed
by the sum of their bits. The stacked matrix tests both a pattern and
its image under this mask. The rank increment is the number of extra
linear constraints that are imposed by the second test.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}

/-- Sign vector of a bit pattern, in the original ±1 convention. -/
def vec (x : J → Bit) : J → ℝ := fun i => (sign (x i) : ℝ)

/-- The product mask for two patterns whose coordinatewise bit sum is s. -/
def mask (s : J → Bit) : Matrix J J ℝ := Matrix.diagonal (fun i => -(sign (s i) : ℝ))

/-- The matrix of both sets of linear constraints. -/
def stack (C : Matrix (Fin t) J ℝ) (s : J → Bit) :=
  Matrix.fromRows C (C * mask s)

/-- Number of additional independent rows after adjoining the transformed equations. -/
def extra (C : Matrix (Fin t) J ℝ) (s : J → Bit) : ℕ := (stack C s).rank - t

/-- Off-diagonal sign correlation under the weights μ. -/
def corr (μ : (J → Bit) → ℝ) (i j : J) : ℝ :=
  ∑ x : J → Bit, μ x * (vec x i * vec x j)

/-- All masks that occur among positive-mass patterns. -/
def masks (μ : (J → Bit) → ℝ) : Finset (J → Bit) :=
  let S := univ.filter fun x => 0 < μ x
  (S ×ˢ S).image fun z => z.1 + z.2

/-- Columns indexed by an ordered basis of the equation space. -/
def goodBasis (C : Matrix (Fin t) J ℝ) (u : Fin t ↪ J) : Prop :=
  (C.submatrix id u).det ≠ 0

/-- Coordinates that belong to just one of two bases. -/
def exposed (u v : Fin t ↪ J) : Finset J :=
  univ.filter fun j => ¬ (j ∈ Set.range u ↔ j ∈ Set.range v)

/-- Excess of the paired return over the all-zero return, charged over the full
rank, with the additional two-basis cost of a residual of rational rank d. -/
def loss (p : ℝ) (k d : ℕ) : ℝ :=
  (mergeAlpha p / (1 - 2*p)^2)^k / (1 - 2*p)^(2*d)

end LazyWalk.Exact
