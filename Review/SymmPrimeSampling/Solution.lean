module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmPrimeProof.Heavy

@[expose] public section

/-! # Recovering short relations from a sample

Paper 11, Lemma D.7 (heavy restrictions are few) and Theorem D.8 (sampling), given the
bounded-torsion Freiman-Ruzsa theorem at the prime `q`. -/

noncomputable section
namespace FiniteMath.Verification.SymmPrimeSampling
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

/-- The direction of the affine span of the image of `I` under `l`. -/
def direction (p : ℕ) {ι V : Type} [AddCommGroup V] [Module (ZMod p) V] (l : ι → V) (I : Finset ι) :
    Submodule (ZMod p) V :=
  Submodule.span (ZMod p) {v | ∃ x ∈ I, ∃ y ∈ I, v = l x - l y}

/-- A set `I` with a map `l` is `K`-spread: the part of `I` mapped into the affine subspace `a + H`
has relative size at most `2^(-c/K)`, where `c` is the codimension of `H ∩ D` in the direction `D`
of the affine span. -/
def SpreadOn (p : ℕ) {ι V : Type} [AddCommGroup V] [Module (ZMod p) V] (K : ℝ) (l : ι → V)
    (I : Finset ι) : Prop :=
  ∀ (H : Submodule (ZMod p) V) (a : V), ((I.filter fun x => l x - a ∈ H).card : ℝ) ≤
    (2:ℝ)^(-((finrank (ZMod p) (direction p l I) : ℝ) -
      finrank (ZMod p) (H ⊓ direction p l I : Submodule (ZMod p) V)) / K) * I.card

/-- Reduction modulo `p`. -/
def red (p t : ℕ) (y : Fin t → ℤ) : Fin t → ZMod p := fun i => (y i : ZMod p)

/-- The point `y - y₀` in the direction `D` of `Y`. -/
def anchored {q t : ℕ} {Y : Finset (Fin t → ℤ)} {y₀ : Fin t → ℤ} (hy₀ : y₀ ∈ Y) (y : Y) :
    direction q (red q t) Y :=
  ⟨red q t y.1 - red q t y₀, Submodule.subset_span ⟨y.1, y.2, y₀, hy₀, rfl⟩⟩

/-- A nonzero functional on `D` is heavy if it vanishes at `y - y₀` with probability at least `2/q`. -/
def Heavy {q t : ℕ} [Fact q.Prime] {Y : Finset (Fin t → ℤ)} {y₀ : Fin t → ℤ} (hy₀ : y₀ ∈ Y)
    (f : Module.Dual (ZMod q) (direction q (red q t) Y)) : Prop :=
  f ≠ 0 ∧ 2/(q:ℝ) * Y.card ≤ ((univ.filter fun y : Y => f (anchored hy₀ y) = 0).card : ℝ)

/-- Lemma D.7. The constant `A` depends on `q` and `K` only. -/
theorem heavy_few (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (C : ℕ) (hFR : FreimanRuzsa q C) (K : ℝ)
    (hK : 1 ≤ K) :
    ∃ A : ℝ, ∀ (t : ℕ) (Y : Finset (Fin t → ℤ)) (y₀ : Fin t → ℤ) (hy₀ : y₀ ∈ Y),
      (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) → SpreadOn q K (red q t) Y →
      (Nat.card {f : Module.Dual (ZMod q) (direction q (red q t) Y) // Heavy hy₀ f} : ℝ) ≤
        (2:ℝ)^(A * (t / Real.logb 2 (t+2))) := by
  obtain ⟨A, -, h⟩ := FiniteMath.SymmPrime.heavy_few hFR K hK
  exact ⟨A, fun t Y y₀ hy₀ _ hs => h t Y y₀ hy₀ hs⟩

/-- Theorem D.8. The sample size is `m t N` for a dictionary of `N` words, and `g t = o(t)`.
Both functions depend on `q` and `K` only. -/
theorem sampling (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) (C : ℕ) (hFR : FreimanRuzsa q C) (K : ℝ)
    (hK : 1 ≤ K) :
    ∃ (g : ℕ → ℝ) (m : ℕ → ℕ → ℕ), Filter.Tendsto (fun t : ℕ => g t / t) Filter.atTop (nhds 0) ∧
      (∀ t N : ℕ, 1 ≤ N → (m t N : ℝ) ≤ Real.logb 2 N / Real.logb 2 ((q:ℝ)/2) + g t) ∧
      ∀ (t : ℕ) (𝒟 : Finset (Fin t → ZMod q)), 𝒟.Nonempty →
        ∀ Y : Finset (Fin t → ℤ), (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) → SpreadOn q K (red q t) Y →
        ∀ y₀ ∈ Y, ∃ y : Fin (m t 𝒟.card) → Fin t → ℤ, (∀ i, y i ∈ Y) ∧
          {h ∈ 𝒟 | ∀ i, h ⬝ᵥ (red q t (y i) - red q t y₀) = 0} =
            {h ∈ 𝒟 | ∀ x ∈ direction q (red q t) Y, h ⬝ᵥ x = 0} := by
  obtain ⟨g, m, h1, h2, h3⟩ := FiniteMath.SymmPrime.sampling hFR hq K hK
  refine ⟨g, m, h1, h2, fun t 𝒟 hD Y _ hs y₀ hy₀ => ?_⟩
  obtain ⟨y, h4, h5⟩ := h3 t 𝒟 hD Y hs y₀ hy₀
  exact ⟨y, h4, filter_congr fun h hh => h5 h hh⟩

end FiniteMath.Verification.SymmPrimeSampling
