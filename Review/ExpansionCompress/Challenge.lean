module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-! # One vector

Lemma 6 of the paper. A block `X` has `R` rows and `N` columns with independent entries from
`{0,1,-1}`, and `V` is a fixed subspace of `ℝ^N`. If a compressible unit vector `x` satisfies
`Xᵀx ∈ V`, then, outside an event of arbitrarily small base, this is seen on boundedly many rows. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionCompress

open Finset Module
open scoped Classical

variable {R N : ℕ}

/-- The letter in row `i` and column `j`. The values 0, 1, 2 stand for the entries 0, 1, -1. -/
abbrev Block (R N : ℕ) := Fin R → Fin N → Fin 3

def letter : Fin 3 → ℝ := ![0, 1, -1]

/-- The probability of `E` when `P(0) = ρ` and `P(±1) = (1-ρ)(1/2 ± δ)`. -/
def pr (ρ δ : ℝ) (E : Block R N → Prop) : ℝ :=
  ∑ x : Block R N, if E x then ∏ i, ∏ j, ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)] (x i j) else 0

/-- Within Euclidean distance `ν` of a vector with at most `α R` nonzero coordinates. -/
def Compressible (α ν : ℝ) (x : EuclideanSpace ℝ (Fin R)) : Prop :=
  ∃ y : EuclideanSpace ℝ (Fin R), ((univ.filter fun i => y i ≠ 0).card : ℝ) ≤ α * R ∧ ‖x - y‖ ≤ ν

/-- Some compressible unit vector `x` satisfies `Xᵀx ∈ V`. -/
def Hit (α ν : ℝ) (V : Submodule ℝ (Fin N → ℝ)) (X : Block R N) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin R), ‖x‖ = 1 ∧ Compressible α ν x ∧
    (fun j => ∑ i, letter (X i j) * x i) ∈ V

/-- `E` depends only on the rows with index in `I`. -/
def DeterminedBy (I : Finset (Fin R)) (E : Block R N → Prop) : Prop :=
  ∀ X Y : Block R N, (∀ i ∈ I, X i = Y i) → (E X ↔ E Y)

/-- Lemma 6. The constants `α`, `ν` and `H` depend only on `c`, `ζ` and the bias budget `T`. The
bound `J` on the offset of the dimensions and the bound `k` on `dim V` come later and affect only
the size `n₀` from which the estimates hold. The estimates are uniform in `V`, in `I` and in the
entry law, also for zeros of positive density up to `1/4`. -/
theorem one_vector (T c ζ : ℝ) (hT : 0 ≤ T) (hc : 1/2 < c) (hζ : 0 < ζ) :
    ∃ α ν : ℝ, ∃ H : ℕ, 0 < α ∧ α ≤ 1/2 ∧ 0 < ν ∧ ν ≤ 1 ∧
      ∀ J k : ℕ, ∃ n₀ : ℕ, ∀ R N : ℕ, n₀ ≤ R → R ≤ N + J → N ≤ R + J →
        ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ 1/4 → |δ| ≤ 1/2 → R * δ^2 ≤ T →
          ∀ V : Submodule ℝ (Fin N → ℝ), finrank ℝ V ≤ k →
            ∃ (F : Block R N → Prop) (E : Finset (Fin R) → Block R N → Prop),
              pr ρ δ F ≤ ζ^R ∧
              (∀ I, I.card ≤ H → DeterminedBy I (E I) ∧ pr ρ δ (E I) ≤ c^R) ∧
              ∀ X, Hit α ν V X → F X ∨ ∃ I, I.card ≤ H ∧ E I X := by
  sorry

end FiniteMath.Verification.ExpansionCompress
end
