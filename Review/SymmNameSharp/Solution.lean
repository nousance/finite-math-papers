module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Review.SymmNameSharpProof.Main

@[expose] public section

/-! # Inner naming over the rationals, and the sharp coefficient of deficiency

Paper 11, Theorem 10.8, and Definitions 10.3 and 10.4 over the rationals. The bounded-torsion
Freiman-Ruzsa theorem at one prime is a hypothesis where Theorem 10.1 is used. -/

noncomputable section
namespace FiniteMath.Verification.SymmNameSharp
open Finset Module
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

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


/-- The sign vector of a Boolean word. -/
def signs {m : ℕ} (b : Fin m → Bool) : Fin m → ℚ := fun i => if b i then 1 else -1

/-- `W` is the flat `L(V)` of all pairs `(x, x+v)` in `ℚ^(2m)`, for `v` in the span `V` of the `k`
sign vectors given by `ω`. The first `m` coordinates are `x`. -/
def IsFlat {m k : ℕ} (ω : Fin k → Fin m → Bool) (W : AffineSubspace ℚ (Fin (m+m) → ℚ)) : Prop :=
  ∀ p, p ∈ W ↔ (fun i => p (Fin.natAdd m i) - p (Fin.castAdd m i)) ∈
    Submodule.span ℚ (Set.range fun j => signs (ω j))

/-- Definitions 10.3 and 10.4 hold over the rationals, as a consequence of Theorem 10.1. -/
theorem naming (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) :
    InnerNaming ℚ ∧ TradeNaming ℚ :=
  ⟨SymmName.inner_naming p Cf hFR, SymmName.inner_trade_naming (SymmName.inner_naming p Cf hFR)⟩

/-- Theorem 10.8. Put `k = ⌊ε m⌋`. The `2^(m k)` families `ω` are the uniform independent sign draws.
For every `δ > 0` there is `η > 0` such that, for large `m` and every fixed catalogue `𝒮` of at most
`2^(η m²)` subspaces, all but a fraction `δ` of the draws give a closed flat of deficiency within `δ m`
of `k`, and every member of `𝒮` costs at least `k - δ m`. -/
theorem sharp (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1/4) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ 𝒮 : Finset (Submodule ℚ (Fin (m+m) → ℚ)),
      Real.logb 2 𝒮.card ≤ η * (m:ℝ)^2 →
      ((univ.filter fun ω : Fin ⌊ε*m⌋₊ → Fin m → Bool =>
        ¬ ∀ W : AffineSubspace ℚ (Fin (m+m) → ℚ), IsFlat ω W →
          Closed W ∧ |deficiency W - ⌊ε*m⌋₊| ≤ δ*m ∧
            ∀ S ∈ 𝒮, (⌊ε*m⌋₊:ℝ) - δ*m ≤ cost S W).card : ℝ) ≤ δ * 2^(m*⌊ε*m⌋₊) :=
  SymmName.sharp p Cf hFR ε hε0 hε δ hδ

/-- The lower bound on the cost needs no hypothesis. The deficiency is always at most `k`. -/
theorem sharp_cost (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1/4) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ 𝒮 : Finset (Submodule ℚ (Fin (m+m) → ℚ)),
      Real.logb 2 𝒮.card ≤ η * (m:ℝ)^2 →
      ((univ.filter fun ω : Fin ⌊ε*m⌋₊ → Fin m → Bool =>
        ¬ ∀ W : AffineSubspace ℚ (Fin (m+m) → ℚ), IsFlat ω W →
          Closed W ∧ deficiency W ≤ ⌊ε*m⌋₊ ∧
            ∀ S ∈ 𝒮, (⌊ε*m⌋₊:ℝ) - δ*m ≤ cost S W).card : ℝ) ≤ δ * 2^(m*⌊ε*m⌋₊) :=
  SymmName.cost_all ε hε0 hε δ hδ

/-- The last sentence: no coefficient `c < 1` in front of the deficiency suffices up to `o(t)`, for
catalogues of `2^(o(t²))` names, `t = 2m`. No hypothesis is needed. -/
theorem no_smaller (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ 𝒮 : Finset (Submodule ℚ (Fin (m+m) → ℚ)),
      Real.logb 2 𝒮.card ≤ η * (m:ℝ)^2 →
      ∃ W : AffineSubspace ℚ (Fin (m+m) → ℚ), Closed W ∧
        ∀ S ∈ 𝒮, c * deficiency W + δ*m ≤ cost S W :=
  SymmName.no_smaller c hc0 hc

end FiniteMath.Verification.SymmNameSharp
