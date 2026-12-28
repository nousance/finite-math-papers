module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmNameFlatsProof.Main

@[expose] public section

/-! # Flats in the cube and the cost of their names

Paper 11, Lemma 10.10, Theorem 10.11, Lemma 10.13 and Proposition 10.9. A flat is an affine
subspace of `K^t`, a name is a linear subspace. The text takes `K = ℚ`. The statements hold
over every field. -/

noncomputable section
namespace FiniteMath.Verification.SymmNameFlats
open Module

variable {K : Type} [Field K] {t : ℕ}

/-- The cube points `W ∩ {0,1}^t` of an affine subspace `W` of `K^t`. -/
def cubeSet (W : AffineSubspace K (Fin t → K)) : Set (Fin t → K) :=
  {x | x ∈ W ∧ ∀ i, x i = 0 ∨ x i = 1}

/-- A closed flat is a nonempty affine subspace spanned by its cube points. -/
def Closed (W : AffineSubspace K (Fin t → K)) : Prop :=
  (cubeSet W).Nonempty ∧ affineSpan K (cubeSet W) = W

/-- The dimension `d` of the direction `D` of `W`. -/
def dim (W : AffineSubspace K (Fin t → K)) : ℕ := finrank K W.direction

/-- The rate `σ = log₂ |W ∩ {0,1}^t|`. -/
def rate (W : AffineSubspace K (Fin t → K)) : ℝ := Real.logb 2 (cubeSet W).ncard

/-- The deficiency `r = d - σ`. -/
def deficiency (W : AffineSubspace K (Fin t → K)) : ℝ := dim W - rate W

/-- The excess `u = dim S - dim (S ∩ D)` of a name `S`. -/
def excess (S : Submodule K (Fin t → K)) (W : AffineSubspace K (Fin t → K)) : ℝ :=
  (finrank K S : ℝ) - finrank K (S ⊓ W.direction : Submodule K (Fin t → K))

/-- The loss `w = d - dim (S ∩ D)` of a name `S`. -/
def loss (S : Submodule K (Fin t → K)) (W : AffineSubspace K (Fin t → K)) : ℝ :=
  (dim W : ℝ) - finrank K (S ⊓ W.direction : Submodule K (Fin t → K))

/-- The cost `w + 3u`. -/
def cost (S : Submodule K (Fin t → K)) (W : AffineSubspace K (Fin t → K)) : ℝ :=
  loss S W + 3 * excess S W

/-- The uniform law of the finite set `Z` is `κ`-spread: an affine subspace that meets `aff Z`
in codimension `c ≥ 1` contains at most a fraction `2^(-c/κ)` of `Z`. -/
def Spread (κ : ℝ) (Z : Set (Fin t → K)) : Prop :=
  ∀ (F : AffineSubspace K (Fin t → K)) (c : ℕ), F ⊓ affineSpan K Z ≠ ⊥ → 1 ≤ c →
    dim (F ⊓ affineSpan K Z) + c = dim (affineSpan K Z) →
      ((Z ∩ F).ncard : ℝ) ≤ 2 ^ (-(c:ℝ) / κ) * Z.ncard

/-- Lemma 10.10 (subflat transfer). In the last clause `W'` is the given flat and `W` the
closed superflat. -/
theorem transfer (W' W : AffineSubspace K (Fin t → K)) (hW' : Closed W') (hW : Closed W)
    (h : W' ≤ W) (S : Submodule K (Fin t → K)) :
    cost S W ≤ cost S W' + ((dim W : ℝ) - dim W') ∧
    excess S W ≤ excess S W' ∧
    (∀ ε : ℝ, cost S W' ≤ deficiency W' + ε →
      cost S W ≤ deficiency W + (rate W - rate W') + ε) ∧
    (∀ ε : ℝ, cost S W ≤ deficiency W + ε →
      cost S W' ≤ deficiency W' + ε + (4 * ((dim W : ℝ) - dim W') - (rate W - rate W'))) :=
  SymmName.transfer W' W hW' hW h S

/-- Theorem 10.11 (spread reduction), first part. -/
theorem spread (W : AffineSubspace K (Fin t → K)) (hW : Closed W) (κ : ℝ) (hκ : 1 < κ) :
    ∃ W' ≤ W, Closed W' ∧ Spread κ (cubeSet W') ∧
      rate W - deficiency W / (κ - 1) ≤ rate W' ∧ deficiency W' ≤ deficiency W :=
  SymmName.spread_exists W hW κ hκ

/-- Theorem 10.11, the consequence for naming: if `κ_t → ∞`, every closed flat `W` has a
`κ_t`-spread closed subflat whose names serve `W` with a further `o(t)` in the slack. -/
theorem spread_naming (κ : ℕ → ℝ) (hκ : Filter.Tendsto κ Filter.atTop Filter.atTop)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ W : AffineSubspace K (Fin t → K), Closed W →
      ∃ W' ≤ W, Closed W' ∧ Spread (κ t) (cubeSet W') ∧
        ∀ (S : Submodule K (Fin t → K)) (ε : ℝ), cost S W' ≤ deficiency W' + ε →
          cost S W ≤ deficiency W + ε + δ * t :=
  SymmName.spread_naming κ hκ δ hδ

/-- Lemma 10.13 (fibre name). `Z' = {x ∈ Z | ψ x = c}` is a largest fibre of `ψ` on the cube
set `Z` of `W`, and `N` is the number of values of `ψ` on `Z`. -/
theorem fibre {E : Type} [AddCommGroup E] [Module K E] (W : AffineSubspace K (Fin t → K))
    (hW : Closed W) (ψ : (Fin t → K) →ᵃ[K] E) (c : E)
    (hc : ∀ c' : E, (cubeSet W ∩ ψ ⁻¹' {c'}).ncard ≤ (cubeSet W ∩ ψ ⁻¹' {c}).ncard) :
    let W' := affineSpan K (cubeSet W ∩ ψ ⁻¹' {c})
    Closed W' ∧ cubeSet W' = cubeSet W ∩ ψ ⁻¹' {c} ∧ W'.direction ≤ W.direction ∧
      excess W'.direction W = 0 ∧
      cost W'.direction W ≤ deficiency W + Real.logb 2 (ψ '' cubeSet W).ncard :=
  SymmName.fibre W hW ψ c hc

/-- Proposition 10.9 (exact two-flat threshold). The natural number `⌈σ₁ - ε⌉₊` is
`m = max (0, ⌈σ₁ - ε⌉)`. -/
theorem two_flat (W₁ W₂ : AffineSubspace K (Fin t → K)) (h₁ : Closed W₁) (h₂ : Closed W₂)
    (hσ : rate W₂ ≤ rate W₁) (ε : ℝ) (hε : 0 ≤ ε) :
    ((∃ S : Submodule K (Fin t → K), cost S W₁ ≤ deficiency W₁ + ε ∧
        cost S W₂ ≤ deficiency W₂ + ε) ↔
      3 * (⌈rate W₁ - ε⌉₊ : ℝ) + rate W₂ - ε ≤
        4 * finrank K (W₁.direction ⊓ W₂.direction : Submodule K (Fin t → K))) ∧
    (3 * (⌈rate W₁ - ε⌉₊ : ℝ) + rate W₂ - ε ≤
        4 * finrank K (W₁.direction ⊓ W₂.direction : Submodule K (Fin t → K)) →
      ∃ S ≤ W₁.direction, finrank K S = ⌈rate W₁ - ε⌉₊ ∧
        cost S W₁ ≤ deficiency W₁ + ε ∧ cost S W₂ ≤ deficiency W₂ + ε) :=
  SymmName.two_flat W₁ W₂ hσ ε hε

end FiniteMath.Verification.SymmNameFlats
