module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmNameCoreProof.Main

@[expose] public section

/-! # Reduction of single-flat naming to a core

Paper 11, Theorem 10.12. No hypothesis is used: the packing of bases (Edmonds) and the atom bound
for sums of independent bits are proved. -/

noncomputable section
namespace FiniteMath.Verification.SymmNameCore
open Finset Module
open scoped Matrix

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

/-- A property of catalogues holds for catalogues of logarithmic size at most `ε t²` in every
large dimension `t`. -/
def Eventually (ε : ℝ) (N : ∀ t : ℕ, Finset (Submodule K (Fin t → K)) → Prop) : Prop :=
  ∃ t₀ : ℕ, ∀ t ≥ t₀, ∃ 𝒮 : Finset (Submodule K (Fin t → K)),
    Real.logb 2 𝒮.card ≤ ε * (t:ℝ)^2 ∧ N t 𝒮

/-- The relation space `Φ = D^⊥` of `W`, for the dot product. -/
def relations (W : AffineSubspace ℚ (Fin t → ℚ)) : Submodule ℚ (Fin t → ℚ) where
  carrier := {φ | ∀ v ∈ W.direction, φ ⬝ᵥ v = 0}
  zero_mem' := fun v _ => zero_dotProduct v
  add_mem' := fun ha hb v hv => by rw [add_dotProduct, ha v hv, hb v hv, add_zero]
  smul_mem' := fun c φ h v hv => by rw [smul_dotProduct, h v hv, smul_zero]

/-- The core condition: the relation space projects to dimension at least `|T|/164` on every
coordinate set `T`. -/
def Core (W : AffineSubspace ℚ (Fin t → ℚ)) : Prop :=
  ∀ T : Finset (Fin t),
    (T.card : ℝ) / 164 ≤ finrank ℚ ((relations W).map (LinearMap.funLeft ℚ ℚ (Subtype.val : T → Fin t)))

/-- Restriction of vectors to the coordinate set `Y`, listed in increasing order. -/
def restrict (Y : Finset (Fin t)) : (Fin t → ℚ) →ₗ[ℚ] (Fin Y.card → ℚ) :=
  LinearMap.funLeft ℚ ℚ (Y.orderEmbOfFin rfl)

/-- The projection of the flat `W` to the coordinates in `Y`. -/
def project (Y : Finset (Fin t)) (W : AffineSubspace ℚ (Fin t → ℚ)) :
    AffineSubspace ℚ (Fin Y.card → ℚ) := W.map (restrict Y).toAffineMap

/-- The single-flat bound of Proposition 10.6 for the closed flats with property `C`: for every
`ε > 0` and all large `t` a catalogue of logarithmic size at most `ε t²` has, for each such flat `W`,
a name of cost at most `r(W) + ε t`. -/
def SingleNaming (C : ∀ t : ℕ, AffineSubspace ℚ (Fin t → ℚ) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → Eventually (K := ℚ) ε fun t 𝒮 =>
    ∀ W : AffineSubspace ℚ (Fin t → ℚ), Closed W → C t W → ∃ S ∈ 𝒮, cost S W ≤ deficiency W + ε * t

theorem relations_eq {t : ℕ} (W : AffineSubspace ℚ (Fin t → ℚ)) : relations W = SymmName.perp W.direction := by
  ext φ; exact SymmName.mem_perp.symm

theorem core_iff {t : ℕ} (W : AffineSubspace ℚ (Fin t → ℚ)) : Core W ↔ SymmName.Core W := by
  unfold Core SymmName.Core
  rw [relations_eq]
  refine forall_congr' fun T => ?_
  rw [div_le_iff₀ (by norm_num), mul_comm]
  norm_cast

/-- The reduction for one flat. Every closed flat `W` has a coordinate set `Y` whose projection `W_c` is a
closed core. The relations of `W_c` are the relations of `W` supported on `Y`. If `h` relations are
discarded, `r(W) ≥ r(W_c) + 3 h`, strictly for `h > 0`, and a name `S` of `W_c`, extended by the whole
space on the other coordinates, costs `3 h` more. -/
theorem core_flat {t : ℕ} (W : AffineSubspace ℚ (Fin t → ℚ)) (hW : Closed W) :
    ∃ (Y : Finset (Fin t)) (h : ℕ), Closed (project Y W) ∧ Core (project Y W) ∧
      (∀ φ : Fin Y.card → ℚ, φ ∈ relations (project Y W) ↔
        ∃ ψ ∈ relations W, (∀ i ∉ Y, ψ i = 0) ∧ restrict Y ψ = φ) ∧
      finrank ℚ (relations W) = finrank ℚ (relations (project Y W)) + h ∧
      deficiency (project Y W) + 3 * h ≤ deficiency W ∧
      (0 < h → deficiency (project Y W) + 3 * h < deficiency W) ∧
      ∀ S : Submodule ℚ (Fin Y.card → ℚ),
        cost (S.comap (restrict Y)) W = cost S (project Y W) + 3 * h:= by
  obtain ⟨Y, h, a, b, c, d, e⟩ := SymmName.core_exists W hW
  refine ⟨Y, h, SymmName.closed_pick _ W hW, (core_iff _).2 a, fun φ => ?_, ?_, c, d, e⟩
  · rw [relations_eq, relations_eq, SymmName.mem_perp]
    change (∀ v ∈ (W.map (SymmName.pick (Y.orderEmbOfFin rfl)).toAffineMap).direction, _) ↔ _
    rw [SymmName.direction_pick]
    exact SymmName.relations_pick Y W.direction φ
  · rw [relations_eq, relations_eq]; exact b

/-- Theorem 10.12 with the spread reduction. If `κ_t → ∞`, one may assume in addition that the
cube set is `κ_t`-spread. -/
theorem core_spread (κ : ℕ → ℝ) (hκ : Filter.Tendsto κ Filter.atTop Filter.atTop)
    (h : ∀ γ : ℝ, 0 < γ → SingleNaming fun t W =>
      γ * t ≤ rate W ∧ Core W ∧ Spread (κ t) (cubeSet W)) :
    SingleNaming fun _ _ => True:= by
  refine SymmName.reduction κ hκ fun γ hγ ε hε => ?_
  obtain ⟨t₀, h₀⟩ := h γ hγ ε hε
  refine ⟨t₀, fun t ht => ?_⟩
  obtain ⟨𝒮, h1, h2⟩ := h₀ t ht
  exact ⟨𝒮, h1, fun W hW h3 => h2 W hW ⟨h3.1, (core_iff _).2 h3.2.1, h3.2.2⟩⟩

/-- Theorem 10.12. For the single-flat bound it suffices to treat closed flats that are rich, for
each fixed `γ > 0`, and are cores. -/
theorem core (h : ∀ γ : ℝ, 0 < γ → SingleNaming fun t W => γ * t ≤ rate W ∧ Core W) :
    SingleNaming fun _ _ => True:= by
  refine core_spread (fun t => t) tendsto_natCast_atTop_atTop fun γ hγ ε hε => ?_
  obtain ⟨t₀, h₀⟩ := h γ hγ ε hε
  refine ⟨t₀, fun t ht => ?_⟩
  obtain ⟨𝒮, h1, h2⟩ := h₀ t ht
  exact ⟨𝒮, h1, fun W hW h3 => h2 W hW ⟨h3.1, h3.2.1⟩⟩

/-- The spread reduction retains the core condition: a closed subflat of a core is a core, so the subflat
of Theorem 10.11 is one. -/
theorem spread_core {t : ℕ} (W : AffineSubspace ℚ (Fin t → ℚ)) (hW : Closed W) (hc : Core W) (κ : ℝ)
    (hκ : 1 < κ) :
    ∃ W' ≤ W, Closed W' ∧ Core W' ∧ Spread κ (cubeSet W') ∧
      rate W - deficiency W / (κ - 1) ≤ rate W' ∧ deficiency W' ≤ deficiency W:= by
  obtain ⟨W', h1, h2, h3, h4⟩ := SymmName.spread_exists W hW κ hκ
  exact ⟨W', h1, h2, (core_iff _).2 (SymmName.core_mono h1 ((core_iff _).1 hc)), h3, h4⟩

end FiniteMath.Verification.SymmNameCore
