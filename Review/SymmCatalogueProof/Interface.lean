module

public import Review.SymmNamingProof.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # The two inputs of the naming theorem

`PeelingInput` supplies a spread subset as in the proof of Theorem 10.1. `ShortInput`
bounds excess using integer growth and the box inequality of Section 7.4. -/

noncomputable section
namespace FiniteMath.SymmNaming
open scoped Pointwise Classical

variable {s : ℕ}

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℕ) : ℝ := Real.logb 2 ((s:ℝ)+2)

/-- `ω_s = sqrt (log₂ (2 T_s) / T_s)`. -/
def smallω (s : ℕ) : ℝ := Real.sqrt (Real.logb 2 (2 * bigT s) / bigT s)

/-- A set of points of the cube, as integer vectors. -/
def IsCube (Y : Finset (Fin s → ℤ)) : Prop := ∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1

/-- The same points as rational vectors. -/
def toRat (Y : Finset (Fin s → ℤ)) : Finset (Fin s → ℚ) := Y.image fun y i => (y i : ℚ)

/-- The lattice `L_Y`, the integer span of the differences of `Y`. -/
def diffLattice (Y : Finset (Fin s → ℤ)) : Submodule ℤ (Fin s → ℤ) :=
  Submodule.span ℤ ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))

/-- The uniform law of `y - y₀` (`y ∈ Y`) on `L_Y / p L_Y` is `K`-spread. -/
def LatSpread (p : ℕ) (K : ℝ) (Y : Finset (Fin s → ℤ)) (y₀ : Fin s → ℤ) : Prop :=
  ∀ (H : AddSubgroup (diffLattice Y)), (∀ x, p • x ∈ H) → ∀ x : diffLattice Y,
    ((Y.filter fun y => ∃ v ∈ H, (v : Fin s → ℤ) = y - y₀ - x).card : ℝ) / Y.card ≤
      (2:ℝ) ^ (-(Real.logb p H.index) / K)

/-- Input 1 (peeling): loss `O(s T_s / K)` bits for a `K`-spread subset. -/
def PeelingInput (p : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℕ) (K : ℝ), 1 ≤ s → 1 ≤ K → ∀ X : Finset (Fin s → ℤ), IsCube X →
    X.Nonempty → ∃ Y ⊆ X, Y.Nonempty ∧ (∀ y₀ ∈ Y, LatSpread p K Y y₀) ∧
      Real.logb 2 ((X.card : ℝ) / Y.card) ≤ C * (s * bigT s) / K

/-- Input 2 (growth and box): for `T_s²`-spread `Y` and `B = ⌈s^ω_s⌉` the excess `u_B` of the
space cut out by the short equations is `O(s ω_s)`. -/
def ShortInput (p : ℕ) : Prop :=
  ∃ (C : ℝ) (s₀ : ℕ), 0 ≤ C ∧ ∀ s : ℕ, s₀ ≤ s → ∀ Y : Finset (Fin s → ℤ), IsCube Y →
    Y.Nonempty → (∀ y₀ ∈ Y, LatSpread p (bigT s ^ 2) Y y₀) →
      (excess ⌈(s:ℝ) ^ smallω s⌉₊ (toRat Y) : ℝ) ≤ C * (s * smallω s)

end FiniteMath.SymmNaming
