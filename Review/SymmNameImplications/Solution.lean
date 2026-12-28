module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Review.SymmNameImplicationsProof.Main

@[expose] public section

/-! # Implications between forms of the naming statement

Paper 11, Proposition 10.6, with Definitions 10.3 and 10.4 and Conjecture 10.5 (which stays a
hypothesis). The statements over `K` hold for every field. -/

noncomputable section
namespace FiniteMath.Verification.SymmNameImplications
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

/-- What inner naming asks of a catalogue, at `ε` and dimension `t`: every nonempty
`P ⊆ {0,1}^t` has a name `S` with `dim S ≥ log₂ |P| - ε t` and `dim S - dim (S ∩ dir P) ≤ ε t`. -/
def InnerNames (ε : ℝ) (𝒮 : Finset (Submodule K (Fin t → K))) : Prop :=
  ∀ P : Set (Fin t → K), P.Nonempty → (∀ x ∈ P, ∀ i, x i = 0 ∨ x i = 1) →
    ∃ S ∈ 𝒮, Real.logb 2 P.ncard - ε * t ≤ finrank K S ∧
      (finrank K S : ℝ) - finrank K (S ⊓ vectorSpan K P : Submodule K (Fin t → K)) ≤ ε * t

/-- What trade naming asks of a catalogue, at `ε` and dimension `t`. -/
def TradeNames (ε : ℝ) (𝒮 : Finset (Submodule K (Fin t → K))) : Prop :=
  ∀ (X Y : Set (Fin t → K)) (σ : ℝ), X.Nonempty → Y.Nonempty →
    (∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) → (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) →
    (2:ℝ) ^ σ ≤ X.ncard → (2:ℝ) ^ σ ≤ Y.ncard →
    ∃ S₁ ∈ 𝒮, ∃ S₂ ∈ 𝒮, σ - ε * t ≤ min (finrank K S₁ : ℝ) (finrank K S₂) -
      2 * (((finrank K S₁ : ℝ) - finrank K (S₁ ⊓ vectorSpan K X : Submodule K (Fin t → K))) +
        ((finrank K S₂ : ℝ) - finrank K (S₂ ⊓ vectorSpan K Y : Submodule K (Fin t → K))))

/-- A property of catalogues holds for catalogues of logarithmic size at most `ε t²` in every
large dimension `t`. -/
def Eventually (ε : ℝ) (N : ∀ t : ℕ, Finset (Submodule K (Fin t → K)) → Prop) : Prop :=
  ∃ t₀ : ℕ, ∀ t ≥ t₀, ∃ 𝒮 : Finset (Submodule K (Fin t → K)),
    Real.logb 2 𝒮.card ≤ ε * (t:ℝ)^2 ∧ N t 𝒮

/-- Definition 10.3, inner naming over `K`. -/
def InnerNaming (K : Type) [Field K] : Prop :=
  ∀ ε : ℝ, 0 < ε → Eventually (K := K) ε fun _ => InnerNames ε

/-- Definition 10.4, trade naming over `K`. -/
def TradeNaming (K : Type) [Field K] : Prop :=
  ∀ ε : ℝ, 0 < ε → Eventually (K := K) ε fun _ => TradeNames ε

/-- The conclusion of Conjecture 10.5 for one flat `W`. The fixed encoding is a partial decoding
map from bit strings to integer vectors. The space `S₁^⊥` for the dot product is `Σ + Λ`, where `Σ`
is spanned by integer vectors with descriptions of at most `ε t` bits and `dim Λ ≤ ε t`. -/
def OrderFreeName (dec : List Bool → Option (Fin t → ℤ)) (ε : ℝ)
    (W : AffineSubspace ℚ (Fin t → ℚ)) : Prop :=
  ∃ S₁ ≤ W.direction, (dim W : ℝ) - finrank ℚ S₁ ≤ deficiency W + ε * t ∧
    ∃ (A : Set (Fin t → ℤ)) (Λ : Submodule ℚ (Fin t → ℚ)),
      (∀ v ∈ A, ∃ b : List Bool, (b.length : ℝ) ≤ ε * t ∧ dec b = some v) ∧
      (finrank ℚ Λ : ℝ) ≤ ε * t ∧
      ∀ h : Fin t → ℚ, (∀ v ∈ S₁, h ⬝ᵥ v = 0) ↔
        h ∈ Submodule.span ℚ ((fun (v : Fin t → ℤ) (i : Fin t) => (v i : ℚ)) '' A) ⊔ Λ

/-- Conjecture 10.5 at fixed `ε` and `γ`, for a given encoding. -/
def OrderFreeAt (dec : ∀ t : ℕ, List Bool → Option (Fin t → ℤ)) (ε γ : ℝ) : Prop :=
  ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ W : AffineSubspace ℚ (Fin t → ℚ), Closed W → γ * t ≤ rate W →
    OrderFreeName (dec t) ε W

/-- Proposition 10.6 (i), with the stated change of `ε`. -/
theorem orderFree_inner_at (dec : ∀ t : ℕ, List Bool → Option (Fin t → ℤ)) (ε : ℝ) (hε : 0 < ε)
    (h : OrderFreeAt dec ε ε) :
    Eventually (K := ℚ) (2 * ε) fun _ => InnerNames (2 * ε) :=
  SymmName.orderFreeAt_inner dec ε hε h

/-- Proposition 10.6 (i), for the full statements. -/
theorem orderFree_inner (dec : ∀ t : ℕ, List Bool → Option (Fin t → ℤ))
    (h : ∀ ε γ : ℝ, 0 < ε → 0 < γ → OrderFreeAt dec ε γ) : InnerNaming ℚ :=
  SymmName.orderFree_naming dec h

/-- Proposition 10.6 (ii). The same catalogue serves, with `5 ε` in place of `ε`. -/
theorem inner_trade_at (ε : ℝ) (𝒮 : Finset (Submodule K (Fin t → K)))
    (h : InnerNames ε 𝒮) : TradeNames (5 * ε) 𝒮 :=
  SymmName.inner_trade h

/-- Proposition 10.6 (ii), for the full statements. -/
theorem inner_trade (h : InnerNaming K) : TradeNaming K :=
  SymmName.inner_trade_naming h

/-- Proposition 10.6 (iii), the single-flat form, with the same catalogue. -/
theorem trade_single (ε : ℝ) (𝒮 : Finset (Submodule K (Fin t → K))) (h : TradeNames ε 𝒮)
    (W : AffineSubspace K (Fin t → K)) (hW : Closed W) :
    ∃ S ∈ 𝒮, cost S W ≤ deficiency W + ε * t :=
  SymmName.trade_single h W hW

end FiniteMath.Verification.SymmNameImplications
