module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SymmCountEncodingProof.Bordered

@[expose] public section

/-! # Encoding a pivot by the rows and columns omitted from its bordered matrix

Paper 11, Theorem 4.2 and a bordered count over any field. The
last factor, the number of families of words on the indices omitted on both
sides, is left as a parameter. The paper bounds it by Lemma C.5 modulo a
prime and by (60) over the rationals. -/

noncomputable section
namespace FiniteMath.Verification.SymmCountEncoding
open Finset
open scoped Classical

variable {K : Type} [Field K] {s d : ℕ}

/-- The pivot bordered by the two bases, with a zero corner. -/
def bordered (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) :
    Matrix (Fin s ⊕ Fin d) (Fin s ⊕ Fin d) K :=
  Matrix.fromBlocks U Λ₂ Λ₁.transpose 0

/-- The indices in `G`, followed by all border indices. -/
def withBorder (d : ℕ) (G : Finset (Fin s)) : ↥G ⊕ Fin d → Fin s ⊕ Fin d :=
  Sum.map Subtype.val id

/-- The 0/1 matrix over `K` given by a Boolean table. -/
def entries (K : Type) [Field K] (U : Fin s → Fin s → Bool) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun i j => if U i j then 1 else 0

/-- The indices `G₀` kept on both sides, for the label `(A, T, Δ₂, Δ₁)`. -/
def kept (A T Δ₂ Δ₁ : Finset (Fin s)) : Finset (Fin s) := A \ (T ∪ Δ₂) ∪ Aᶜ \ (T ∪ Δ₁)

/-- The invertible block `Π` of the bordered matrix. -/
def core (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (T Δ₂ Δ₁ : Finset (Fin s)) : Matrix (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) K :=
  (bordered U Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) (withBorder d (T ∪ Δ₁)ᶜ)

/-- The symmetric 0/1 matrices for which (2), (3) and (4) of Lemma 4.1 hold with this label. -/
def Labelled (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (A T Δ₂ Δ₁ : Finset (Fin s))
    (U : Fin s → Fin s → Bool) : Prop :=
  (∀ i j, U i j = U j i) ∧
  (∀ c ∈ Δ₂, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ A \ (T ∪ Δ₂), α i = 0) ∧
    (entries K U).row c = Matrix.vecMul α (entries K U) + Λ₁.mulVec β ∧
    Λ₂.row c = Matrix.vecMul α Λ₂) ∧
  (∀ c ∈ Δ₁, ∃ (α : Fin s → K) (β : Fin d → K), (∀ i ∉ Aᶜ \ (T ∪ Δ₁), α i = 0) ∧
    (entries K U).col c = (entries K U).mulVec α + Λ₂.mulVec β ∧
    Λ₁.row c = Matrix.vecMul α Λ₁) ∧
  ∃ P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K,
    core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1 ∧ P * core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1 ∧
    bordered (entries K U) Λ₁ Λ₂ =
      (bordered (entries K U) Λ₁ Λ₂).submatrix id (withBorder d (T ∪ Δ₁)ᶜ) * P *
        (bordered (entries K U) Λ₁ Λ₂).submatrix (withBorder d (T ∪ Δ₂)ᶜ) id

/-- A binary word on `G`, extended by zero. -/
def spread (K : Type) [Field K] {G : Finset (Fin s)} (x : ↥G → Bool) : Fin s → K :=
  fun i => if h : i ∈ G then (if x ⟨i, h⟩ then 1 else 0) else 0

/-- The row of an omitted index `c` at the columns of `Π`, as an affine function
of its word `x` on `G₀`. -/
def rowMap (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (c : Fin s) (x : ↥(kept A T Δ₂ Δ₁) → Bool) : ↥(T ∪ Δ₁)ᶜ ⊕ Fin d → K :=
  Sum.elim
    (fun i => if i.1 ∈ kept A T Δ₂ Δ₁ then spread K x i else
      Matrix.vecMul (fun k => bordered U Λ₁ Λ₂ (Sum.inl i.1) (withBorder d _ k)) P ⬝ᵥ
        Sum.elim (fun r => spread K x r.1) (Λ₁ c))
    (Λ₂ c)

/-- The column of an omitted index `c` at the rows of `Π`. -/
def colMap (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (c : Fin s) (x : ↥(kept A T Δ₂ Δ₁) → Bool) : ↥(T ∪ Δ₂)ᶜ ⊕ Fin d → K :=
  Sum.elim
    (fun i => if i.1 ∈ kept A T Δ₂ Δ₁ then spread K x i else
      Sum.elim (fun r => spread K x r.1) (Λ₂ c) ⬝ᵥ
        P.mulVec (fun k => bordered U Λ₁ Λ₂ (withBorder d _ k) (Sum.inl i.1)))
    (Λ₁ c)

/-- The test at two omitted indices with words `x`, `x'`. -/
def Fits (U : Matrix (Fin s) (Fin s) K) (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K)
    (A T Δ₂ Δ₁ : Finset (Fin s)) (P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K)
    (c c' : Fin s) (x x' : ↥(kept A T Δ₂ Δ₁) → Bool) : Prop :=
  rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x ⬝ᵥ P.mulVec (colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x') = 0 ∨
  rowMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c x ⬝ᵥ P.mulVec (colMap U Λ₁ Λ₂ A T Δ₂ Δ₁ P c' x') = 1

/-- The rank of the rows of `Λ` in `X`. -/
def rowsRank (Λ : Matrix (Fin s) (Fin d) K) (X : Finset (Fin s)) : ℕ :=
  (Λ.submatrix (fun i : X => i.1) id).rank

/-- The encoding of Theorem 4.2, with an arbitrary bound `M` for the number of
families of words on the indices omitted on both sides. -/
theorem encoding (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (A T Δ₂ Δ₁ : Finset (Fin s))
    (h2 : Δ₂ ⊆ A \ T) (h1 : Δ₁ ⊆ Aᶜ \ T) (δ : ℕ) (c2 : Δ₂.card = δ) (c1 : Δ₁.card = δ)
    (g e M : ℕ) (hg : (kept A T Δ₂ Δ₁).card = g)
    (he : e = rowsRank Λ₁ (A \ (T ∪ Δ₂)) + rowsRank Λ₂ (Aᶜ \ (T ∪ Δ₁)))
    (hM : ∀ U, Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U →
      ∀ P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K,
      core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1 → P * core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1 →
      ((univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Bool)).filter fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 →
          Fits (entries K U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')).card ≤ M) :
    ((univ : Finset (Fin s → Fin s → Bool)).filter (Labelled Λ₁ Λ₂ A T Δ₂ Δ₁)).card ≤
      2 ^ (g*(g+1)/2 + δ*(g+e) + δ*(δ+1)) * M := by
  exact FiniteMath.SymmCount.encoding Λ₁ Λ₂ A T Δ₂ Δ₁ h2 h1 δ c2 c1 g e M hg he hM

/-- A bordered bound from Theorem 4.2 and Lemma 4.3, with list costs left open. If they
cost at most half of `|T| (s-κ+d)` bits, up to `E`, then bordered rank at
most `s+r` leaves `s²/2 - ds/4 + rs/2` bits, up to `E + 5s`. -/
theorem bordered_count (Λ₁ Λ₂ : Matrix (Fin s) (Fin d) K) (h₁ : Λ₁.rank = d) (h₂ : Λ₂.rank = d)
    (hd : 2*d ≤ s) (r : ℕ) (E : ℝ)
    (hE : ∀ (A T Δ₂ Δ₁ : Finset (Fin s)) (κ δ : ℕ), Δ₂ ⊆ A \ T → Δ₁ ⊆ Aᶜ \ T →
      Δ₂.card = δ → Δ₁.card = δ → T.card + δ = κ → κ + d ≤ s →
      (kept A T Δ₂ Δ₁).card + κ + δ = s →
      ∀ U, Labelled Λ₁ Λ₂ A T Δ₂ Δ₁ U →
      ∀ P : Matrix (↥(T ∪ Δ₁)ᶜ ⊕ Fin d) (↥(T ∪ Δ₂)ᶜ ⊕ Fin d) K,
      core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ * P = 1 → P * core (entries K U) Λ₁ Λ₂ T Δ₂ Δ₁ = 1 →
      (((univ : Finset (↥T → ↥(kept A T Δ₂ Δ₁) → Bool)).filter fun x =>
        ∀ c c' : ↥T, c.1 < c'.1 →
          Fits (entries K U) Λ₁ Λ₂ A T Δ₂ Δ₁ P c.1 c'.1 (x c) (x c')).card : ℝ) ≤
        (2:ℝ) ^ (((κ:ℝ)-δ) * (s-κ+d) / 2 + E)) :
    (((univ : Finset (Fin s → Fin s → Bool)).filter fun U =>
      (∀ i j, U i j = U j i) ∧ (bordered (entries K U) Λ₁ Λ₂).rank ≤ s + r).card : ℝ) ≤
      (2:ℝ) ^ ((s:ℝ)^2/2 - d*s/4 + r*s/2 + E + 5*s) := by
  exact FiniteMath.SymmCount.bordered_count Λ₁ Λ₂ h₁ h₂ hd r E hE

end FiniteMath.Verification.SymmCountEncoding
