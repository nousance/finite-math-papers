module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmNamingGrowthProof.Main

@[expose] public section

/-! # Integer growth

Paper 11, (65) in Section 7.4 at `K = K₀`. A set `Y` of cube points whose uniform law is
`⌈T_s²⌉`-spread in its own difference lattice modulo `p` (as retained by Lemma 7.2) has
`log₂ |sY| ≥ d log₂ s - O(s log₂ (2 T_s))`. The bounded-torsion Freiman-Ruzsa theorem at the
prime `p` is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmNamingGrowth
open Module
open scoped Pointwise Classical

variable {s : ℕ}

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- `T_s = log₂ (s+2)`. -/
def scaleT (s : ℕ) : ℝ := Real.logb 2 ((s:ℝ)+2)

/-- The lattice `L_Y`, the integer span of the differences of `Y`. -/
def diffLattice (Y : Finset (Fin s → ℤ)) : Submodule ℤ (Fin s → ℤ) :=
  Submodule.span ℤ ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))

/-- `d_Y`, the dimension of the rational span of the differences of `Y`. -/
def diffDim (Y : Finset (Fin s → ℤ)) : ℕ :=
  finrank ℚ (Submodule.span ℚ ((fun v : Fin s → ℤ => fun i => (v i : ℚ)) ''
    ((Y : Set (Fin s → ℤ)) - (Y : Set (Fin s → ℤ)))))

/-- The uniform law of `y - y₀` (`y ∈ Y`) on `L_Y / p L_Y` is `K`-spread. -/
def Spread (p : ℕ) (K : ℝ) (Y : Finset (Fin s → ℤ)) (y₀ : Fin s → ℤ) : Prop :=
  ∀ (H : AddSubgroup (diffLattice Y)), (∀ x, p • x ∈ H) → ∀ x : diffLattice Y,
    ((Y.filter fun y => ∃ v ∈ H, (v : Fin s → ℤ) = y - y₀ - x).card : ℝ) / Y.card ≤
      (2:ℝ) ^ (-(Real.logb p H.index) / K)

/-- The sumset `m Y` of sums of `m` points of `Y`, repetitions allowed. -/
def sumset (m : ℕ) (Y : Finset (Fin s → ℤ)) : Finset (Fin s → ℤ) :=
  (Fintype.piFinset fun _ : Fin m => Y).image fun f => ∑ i, f i

/-- Integer growth. The constant `C` depends only on `p` and on the Freiman-Ruzsa exponent. -/
theorem growth (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) :
    ∃ C : ℝ, ∀ s : ℕ, 1 ≤ s → ∀ Y : Finset (Fin s → ℤ), (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) →
      ∀ y₀ ∈ Y, Spread p ⌈scaleT s ^ 2⌉₊ Y y₀ →
        diffDim Y * Real.logb 2 s - C * (s * Real.logb 2 (2 * scaleT s)) ≤
          Real.logb 2 (sumset s Y).card := by
  obtain ⟨C, h⟩ := FiniteMath.SymmNaming.integer_growth Cf hFR
  refine ⟨C, fun s hs Y hY y₀ h0 hsp => ?_⟩
  have h1 := h s hs Y hY y₀ h0 hsp
  have h2 : sumset s Y = FiniteMath.SymmNaming.sums s Y := by
    ext t
    rw [FiniteMath.SymmNaming.mem_sums]
    unfold sumset
    rw [Finset.mem_image]
    simp only [Fintype.mem_piFinset]
  rw [h2]
  exact h1

end FiniteMath.Verification.SymmNamingGrowth
