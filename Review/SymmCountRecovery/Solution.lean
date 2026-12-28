module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmCountRecoveryProof.Cube

@[expose] public section

/-! # Exact equations from a short sample

Paper 11, Lemma 7.5 (heavy exact restrictions) and Lemma 7.6 (sample recovery). `Y` is a set
of cube points, `L_Y` the integer span of its differences, `y₀` a point of `Y`, and the law of
`y - y₀` for uniform `y` in `Y` is `K₀`-spread on `L_Y / p L_Y`, with `K₀ = ⌈T_s²⌉`. The prime `p`
is arbitrary (the paper takes `p = 3`). The bounded-torsion Freiman-Ruzsa theorem is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmCountRecovery
open Finset
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℕ) : ℝ := Real.logb 2 ((s:ℝ)+2)

variable {s : ℕ}

/-- The lattice `L_Y`, the integer span of the differences of `Y`. -/
def diffLattice (Y : Finset (Fin s → ℤ)) : Submodule ℤ (Fin s → ℤ) :=
  Submodule.span ℤ ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))

/-- The rational span `D_Y` of the differences of `Y`. -/
def diffSpan (Y : Finset (Fin s → ℤ)) : Submodule ℚ (Fin s → ℚ) :=
  Submodule.span ℚ ((fun (v : Fin s → ℤ) (i : Fin s) => (v i : ℚ)) ''
    ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ))))

/-- The anchored point `y - y₀`, an element of `L_Y`. -/
def anchored (Y : Finset (Fin s → ℤ)) (y₀ y : Y) : diffLattice Y :=
  ⟨y.1 - y₀.1, Submodule.subset_span ⟨y.1, y.2, y₀.1, y₀.2, rfl⟩⟩

/-- The uniform law of `y - y₀` on `L_Y / p L_Y` is `K`-spread: a coset of a subgroup
`H ⊇ p L_Y` of index `p^c` has mass at most `2^(-c/K)`. -/
def Spread (p : ℕ) (K : ℝ) (Y : Finset (Fin s → ℤ)) (y₀ : Y) : Prop :=
  ∀ (H : AddSubgroup (diffLattice Y)), (∀ x, p • x ∈ H) → ∀ x : diffLattice Y,
    ((univ.filter fun y : Y => anchored Y y₀ y - x ∈ H).card : ℝ) / Fintype.card Y ≤
      (2:ℝ) ^ (-(Real.logb p H.index) / K)

/-- The homomorphisms `f : L_Y → ℤ` with `|f| ≤ s^A` on `Y - y₀` and `Pr (f (X) = 0) ≥ s^(-β)`. -/
def heavy (β A : ℝ) (Y : Finset (Fin s → ℤ)) (y₀ : Y) : Set (diffLattice Y →+ ℤ) :=
  {f | (∀ y, |((f (anchored Y y₀ y) : ℤ) : ℝ)| ≤ (s:ℝ)^A) ∧
    (s:ℝ)^(-β) ≤ ((univ.filter fun y => f (anchored Y y₀ y) = 0).card : ℝ) / Y.card}

/-- Lemma 7.5 with the exponent `β`: at most `2^(C s / T_s^10)` heavy homomorphisms. -/
def HeavyRestrictions (p : ℕ) (β : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ s : ℕ, 1 ≤ s → ∀ Y : Finset (Fin s → ℤ),
    (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) → ∀ y₀ : Y, Spread p ⌈bigT s ^ 2⌉₊ Y y₀ →
      (heavy β A Y y₀).Finite ∧ ((heavy β A Y y₀).ncard : ℝ) ≤ (2:ℝ)^(C*(s/bigT s^10))

/-- Lemma 7.6 with the exponent `β`: for large `s` a sample of the stated length `m` recovers
exactly the dictionary words orthogonal to `D_Y`. -/
def SampleRecovery (p : ℕ) (β : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ Y : Finset (Fin s → ℤ),
    (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) → ∀ y₀ : Y, Spread p ⌈bigT s ^ 2⌉₊ Y y₀ →
      ∀ D : Finset (Fin s → ℤ), D.Nonempty → (∀ h ∈ D, ∀ i, |(h i : ℝ)| ≤ (s:ℝ)^(A-1)) →
        ∃ ys : Fin ⌈max ((Real.logb 2 D.card + 2) / (β * Real.logb 2 s)) (s / bigT s^6)⌉₊ → Y,
          {h ∈ (D : Set (Fin s → ℤ)) | ∀ i, h ⬝ᵥ ((ys i).1 - y₀.1) = 0} =
            {h ∈ (D : Set (Fin s → ℤ)) | ∀ v ∈ diffSpan Y, (fun i => (h i : ℚ)) ⬝ᵥ v = 0}

/-- Lemmas 7.5 and 7.6, with a common `β > 0`. -/
theorem recovery (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) :
    ∃ β : ℝ, 0 < β ∧ HeavyRestrictions p β ∧ SampleRecovery p β := by
  obtain ⟨c, hc⟩ := FiniteMath.SymmCount.character_bias_sample p Cf hFR
  refine ⟨FiniteMath.SymmCount.heavyExp c, FiniteMath.SymmCount.heavyExp_pos c, ?_, ?_⟩
  · intro A hA
    obtain ⟨C, -, h⟩ := FiniteMath.SymmCount.heavy_cube hc A hA.le
    exact ⟨C, fun s hs Y _ y₀ hX => h s hs Y y₀ hX⟩
  · intro A hA
    obtain ⟨s₀, -, h⟩ := FiniteMath.SymmCount.recover_cube hc A hA
    refine ⟨s₀, fun s hs Y hY y₀ hX D hD hval => ?_⟩
    have hK := FiniteMath.SymmCount.ceil_logT s
    obtain ⟨ys, hys⟩ := h s hs Y hY y₀ _ hK.1 hK.2 hX D hD hval _
      ((le_max_left _ _).trans (Nat.le_ceil _)) ((le_max_right _ _).trans (Nat.le_ceil _))
    refine ⟨ys, Set.ext fun h => ?_⟩
    exact and_congr_right fun hh => hys h hh

end FiniteMath.Verification.SymmCountRecovery
