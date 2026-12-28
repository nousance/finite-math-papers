module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Basic.Real.Basic
public import Review.SymmCountStructureProof.Structure
public import Review.SymmCountStructureProof.Scalar

@[expose] public section

/-! # Omitted rows and columns of a bordered pivot

Paper 11, Lemmas 4.1 and 4.3. The matrix `U` of order `s` is bordered by
bases `Λ₁`, `Λ₂` of two `d`-dimensional spaces. The statements hold over
every field, in particular over a prime field and over the rationals. -/

noncomputable section
namespace FiniteMath.Verification.SymmCountStructure
open Finset
open scoped Classical

variable {K : Type} [Field K] {s d : ℕ}

/-- The pivot bordered by the two bases, with a zero corner. -/
def bordered (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) :
    Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) K :=
  Matrix.fromBlocks U Λ₂ Λ₁.transpose 0

/-- The space `L₂` of row relations of the bordered matrix. -/
def RowKernel (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (v : Fin s → K) : Prop :=
  Matrix.vecMul v Λ₂ = 0 ∧ ∃ μ : Fin d → K, Matrix.vecMul v U = Λ₁.mulVec μ

/-- The space `L₁` of column relations of the bordered matrix. -/
def ColumnKernel (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (w : Fin s → K) : Prop :=
  Matrix.vecMul w Λ₁ = 0 ∧ ∃ μ : Fin d → K, U.mulVec w = Λ₂.mulVec μ

/-- Independence in the matroid of coordinate functionals restricted to `L`:
restriction to the coordinates in `X` is onto. -/
def Independent (L : (Fin s → K) → Prop) (X : Finset (Fin s)) : Prop :=
  ∀ c : Fin s → K, ∃ v, L v ∧ ∀ i ∈ X, v i = c i

/-- For a basis, restriction is bijective. -/
def IsBasis (L : (Fin s → K) → Prop) (X : Finset (Fin s)) : Prop :=
  ∀ c : X → K, ∃! v, L v ∧ ∀ i : X, v i = c i

/-- The indices in `G`, followed by all border indices. -/
def withBorder (d : ℕ) (G : Finset (Fin s)) : ↥G ⊕ Fin d → Fin s ⊕ Fin d :=
  Sum.map Subtype.val id

/-- Lemma 4.1. Symmetry of `U` is not needed. `G₀` is `A \ (T ∪ Δ₂) ∪ Aᶜ \ (T ∪ Δ₁)`. -/
theorem structure_lemma (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d) (κ δ : ℕ)
    (hκ : (bordered U Λ₁ Λ₂).rank + κ = s + d) (hδ : δ ≤ κ)
    (hmax : IsGreatest {k : ℕ | ∃ X : Finset (Fin s), X.card = k ∧
      Independent (ColumnKernel U Λ₁ Λ₂) X ∧ Independent (RowKernel U Λ₁ Λ₂) X} (κ - δ)) :
    ∃ A T Δ₂ Δ₁ : Finset (Fin s), Δ₂ ⊆ A \ T ∧ Δ₁ ⊆ Aᶜ \ T ∧
      T.card = κ - δ ∧ Δ₁.card = δ ∧ Δ₂.card = δ ∧
      -- (1)
      IsBasis (RowKernel U Λ₁ Λ₂) (T ∪ Δ₂) ∧ IsBasis (ColumnKernel U Λ₁ Λ₂) (T ∪ Δ₁) ∧
      (A \ (T ∪ Δ₂) ∪ Aᶜ \ (T ∪ Δ₁)).card + κ + δ = s ∧
      A \ (T ∪ Δ₂) ∪ Aᶜ \ (T ∪ Δ₁) ∪ Δ₁ = (T ∪ Δ₂)ᶜ ∧
      A \ (T ∪ Δ₂) ∪ Aᶜ \ (T ∪ Δ₁) ∪ Δ₂ = (T ∪ Δ₁)ᶜ ∧
      -- (2)
      (∀ c ∈ Δ₂, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ A \ (T ∪ Δ₂), α i = 0) ∧
        U.row c = Matrix.vecMul α U + Λ₁.mulVec β ∧ Λ₂.row c = Matrix.vecMul α Λ₂) ∧
      -- (3)
      (∀ c ∈ Δ₁, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ Aᶜ \ (T ∪ Δ₁), α i = 0) ∧
        U.col c = U.mulVec α + Λ₂.mulVec β ∧ Λ₁.row c = Matrix.vecMul α Λ₁) ∧
      -- (4)
      ∃ P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K,
        (bordered U Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) (withBorder d (T ∪ Δ₁)ᶜ) * P = 1 ∧
        P * (bordered U Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) (withBorder d (T ∪ Δ₁)ᶜ) = 1 ∧
        bordered U Λ₁ Λ₂ = (bordered U Λ₁ Λ₂).submatrix id (withBorder d (T ∪ Δ₁)ᶜ) * P *
          (bordered U Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) id := by
  exact FiniteMath.SymmCount.structure_lemma U Λ₁ Λ₂ h₁ h₂ κ δ hκ hδ hmax

/-- The dimension of either kernel is `κ`, so a basis has `κ` elements. -/
theorem basis_card (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d) (κ : ℕ)
    (hκ : (bordered U Λ₁ Λ₂).rank + κ = s + d) (X : Finset (Fin s)) :
    (IsBasis (RowKernel U Λ₁ Λ₂) X → X.card = κ) ∧
      (IsBasis (ColumnKernel U Λ₁ Λ₂) X → X.card = κ) := by
  exact FiniteMath.SymmCount.basis_card U Λ₁ Λ₂ h₁ h₂ κ hκ X

/-- Lemma 4.3, over the real numbers. -/
theorem scalar (s d κ δ e : ℝ) (hd : 0 ≤ d) (hds : d ≤ s/2) (hκ : 0 ≤ κ) (hκs : κ ≤ s - d)
    (hδ : 0 ≤ δ) (hδκ : δ ≤ min κ (s-κ)) (he : 0 ≤ e) (hes : e ≤ min (2*d) (s-κ-δ)) :
    d*s/2 - s * max (d-κ) 0 ≤ κ*(s-d) + δ*(s-κ+d-δ-2*e) := by
  exact FiniteMath.SymmCount.scalar s d κ δ e hd hds hκ hκs hδ hδκ he hes

end FiniteMath.Verification.SymmCountStructure
