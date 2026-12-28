module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.ExpansionConditionalMeanProof.Mean

@[expose] public section

/-!
# A conditional mean for random sign matrices

Take an m × n matrix of independent fair signs, m ≤ n, and condition on row deficiency
exactly k or at least k. The columns span a space V of dimension equal to the rank. Its
score is (2α)^d M / Z, where d is the codimension of V, M is the probability that
independent fair signs lie in V and Z the probability that independent lazy steps do.
For a square we take the larger score of the column span and the row span.

The conditional mean of one minus the score is found to first order in 1/m, uniformly in n
and in the step probability p.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionConditionalMean

open Finset Module
open scoped Classical Matrix

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)
abbrev Board (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

variable {m n : ℕ}

/-- The sign named by a truth value. -/
def unit (e : Bool) : ℝ := if e then 1 else -1

/-- The sign matrix named by an array of truth values. -/
def matrix (x : Fin m → Fin n → Bool) : Board m n := Matrix.of fun i j => unit (x i j)

/-- Probability that independent fair signs lie in V. -/
def fair (V : Space m) : ℝ :=
  (((univ : Finset (Fin m → Bool)).filter fun y => (fun i => unit (y i)) ∈ V).card : ℝ) / 2^m

/-- Probability that independent lazy steps, with mass p at each of 1 and −1, lie in V. -/
def mass (p : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if (fun i => ![(0:ℝ),1,-1] (y i)) ∈ V
    then ∏ i, ![1-2*p,p,p] (y i) else 0

/-- α, the probability that two equal lazy steps cancel. -/
def pairMass (p : ℝ) : ℝ := 1 - 4*p + 6*p^2

/-- The score (2α)^d M / Z of a space of codimension d. -/
def score (p : ℝ) (V : Space m) : ℝ :=
  (2 * pairMass p)^(m - finrank ℝ V) * fair V / mass p V

/-- The score of a matrix with kernel V at the target zero, for ordinary real rank. -/
def matrixScore {N : Type} (p : ℝ) (A : Matrix N (Fin m) ℝ) : ℝ :=
  (2 * pairMass p)^A.rank *
      ((((univ : Finset (Fin m → Bool)).filter fun y =>
        A.mulVec (fun i => unit (y i)) = 0).card : ℝ) / 2^m) /
    ∑ y : Fin m → Fin 3, if A.mulVec (fun i => ![(0:ℝ),1,-1] (y i)) = 0
      then ∏ i, ![1-2*p,p,p] (y i) else 0

/-- The span of the columns of a matrix with m rows. -/
def columnSpan (X : Board m n) : Space m := Submodule.span ℝ (Set.range X.col)

/-- U: the score of the column span, and for a square the larger score of the column span
and the row span. -/
def matrixValue (p : ℝ) (X : Board m n) : ℝ :=
  if m = n then max (score p (columnSpan X)) (score p (columnSpan Xᵀ)) else score p (columnSpan X)

/-- The row deficiency is exactly k if `point` is true, and at least k otherwise. -/
def deficient (point : Bool) (k : ℕ) (X : Board m n) : Prop :=
  if point then X.rank + k = m else X.rank + k ≤ m

/-- E[1 − U | E] for a uniform sign matrix of size m × n. -/
def conditionalMean (point : Bool) (p : ℝ) (k m n : ℕ) : ℝ :=
  (∑ x : Fin m → Fin n → Bool, if deficient point k (matrix x) then 1 - matrixValue p (matrix x)
    else 0) /
  (∑ x : Fin m → Fin n → Bool, if deficient point k (matrix x) then 1 else 0)

/-- t₃ = α²/(q³ + 2p³). -/
def tripleScore (p : ℝ) : ℝ := pairMass p ^ 2 / ((1 - 2*p)^3 + 2*p^3)

/-- The score of a matrix at target zero depends only on its kernel. -/
theorem kernel_score {N : Type} [Fintype N] (p : ℝ) (A : Matrix N (Fin m) ℝ) :
    matrixScore p A = score p (LinearMap.ker A.mulVecLin) := by
  exact WalkMean.kernel_score p A

/-- Both conditioning events have positive probability. -/
theorem event_possible (point : Bool) (k m n : ℕ) (hk : k < m) (hmn : m ≤ n) :
    0 < ∑ x : Fin m → Fin n → Bool, if deficient point k (matrix x) then (1:ℝ) else 0 := by
  exact WalkMean.over_pos point k m n hk hmn

/-- The conditional mean to first order. One constant serves all m > k, all n ≥ m, all p
in (0, 1/32] and both events. -/
theorem conditional_mean (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, ∀ m n : ℕ, k < m → m ≤ n → ∀ p : ℝ, 0 < p → p ≤ 1/32 → ∀ point : Bool,
      |conditionalMean point p k m n - (1 - tripleScore p) * (2 * k * ((k:ℝ) - 1) / (3 * m))| ≤
        C / (m:ℝ)^2 := by
  obtain ⟨C, hC⟩ := WalkMean.conditional_mean k hk
  refine ⟨C, fun m n hkm hmn p hp hle point => ?_⟩
  have h := hC m n hkm hmn p hp hle point
  rw [show 2 * (k:ℝ) * ((k:ℝ) - 1) / (3 * m) = WalkMean.rho k / m by
    unfold WalkMean.rho; rw [div_div]]
  exact h

end FiniteMath.Verification.ExpansionConditionalMean
