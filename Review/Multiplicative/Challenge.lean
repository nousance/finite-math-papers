module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Separately stated targets (intentional challenge holes) for the stronger multiplicative proof layer

The four targets state the Shannon estimate, the dimension-uniform
subspace gap, the original-alphabet off-dominant probability bound, and
the complete two-term expansion for the tail and exact corank.

These statements were written in the same collaborative session as the
proofs, not by an independent author.
-/

noncomputable section
namespace JSS

open Matrix

variable {q n m : ℕ} [Fact q.Prime]

def NoShortRight {I K : Type} [Fintype K] (W : ℕ) (A : Matrix I K (ZMod q)) : Prop :=
  ∀ x : K → ZMod q, x ≠ 0 → A.mulVec x = 0 →
    W < (Finset.univ.filter (fun i => x i ≠ 0)).card

def DenseResidual (W r : ℕ) (X : Matrix (Fin m) (Fin n) ℤ_[q]) : Prop :=
  (X.map (fun z : ℤ_[q] => (z : ℚ_[q]))).rank + r ≤ min m n ∧
  NoShortRight W (X.map PadicInt.toZMod) ∧
  NoShortRight W (X.map PadicInt.toZMod)ᵀ

end JSS

namespace FiniteMath.Review.Multiplicative
open Finset Filter Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] [Nontrivial ι]
variable {q : ℕ} [Fact q.Prime]

theorem dense_entropy (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1) (a : ι → ℤ_[q])
    (ha : Function.Injective (fun i => PadicInt.toZMod (a i)))
    (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, n ≤ m → m ≤ 2*n → ∀ U : Matrix (Fin m) (Fin n) ℤ_[q],
        (∑ X : Matrix (Fin m) (Fin n) ι, if JSS.DenseResidual W r (X.map a + U) then
          ∏ i, ∏ j, w (X i j) else 0) ≤
        Real.exp (-(-(∑ i, w i * Real.log (w i)) - ε) * r * n) := by
  sorry

def zeroBlock {J : Type} [Fintype J] [DecidableEq J]
    (S : Submodule (ZMod q) (J → ZMod q)) (d : ℕ) : Prop :=
  ∃ p : J → Prop, Fintype.card {j // p j} = d ∧
    ∀ x ∈ S, ∀ i : {j // p j}, x i = 0

def copyBlock {J : Type} [Fintype J] [DecidableEq J]
    (μ : ZMod q → ℝ) (S : Submodule (ZMod q) (J → ZMod q)) (d : ℕ) : Prop :=
  ∃ p : J → Prop, Fintype.card {j // p j} = d ∧
    ∃ s : {j // ¬p j}, ∀ i : {j // p j}, ∃ u : (ZMod q)ˣ,
      (∀ x, μ ((u : ZMod q) * x) = μ x) ∧
      ∀ x ∈ S, x i = (u : ZMod q) * x s

theorem subspace_gap (μ : ZMod q → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x = 1)
    (hn : ∃ x y, 0 < μ x ∧ 0 < μ y ∧ μ x ≠ μ y)
    (d : ℕ) (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ (J : Type) [Fintype J] [DecidableEq J]
      (S : Submodule (ZMod q) (J → ZMod q)),
      d ≤ Module.finrank (ZMod q) ((J → ZMod q) ⧸ S) →
      ¬zeroBlock S d → ¬copyBlock μ S d →
      (∑ x : J → ZMod q, if x ∈ S then ∏ j, μ (x j) else 0) ≤
        max (μ 0 ^ d) (∑ x, μ x ^ (d + 1)) - η := by
  sorry

variable {F : Type*} [Field F]

def lawMultiplier (w : ι → ℝ) (a : ι → F) (t : F) : Prop :=
  t ≠ 0 ∧ ∃ σ : ι ≃ ι, (∀ i, w (σ i) = w i) ∧ ∀ i, a (σ i) = t * a i

def zeroRows {n : ℕ} (k : ℕ) (X : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j, X i j = 0

def proportionalRows {n : ℕ} (G : Set F) (k : ℕ) (X : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ S : Finset (Fin n), S.card = k+1 ∧ ∃ r ∈ S, ∃ g : Fin n → F,
    g r = 1 ∧ (∀ i ∈ S, g i ≠ 0 ∧ g i ∈ G) ∧
      ∀ i ∈ S, ∀ j, X i j = g i * X r j

def dominant {n : ℕ} (G : Set F) (k : ℕ) (X : Matrix (Fin n) (Fin n) F) : Prop :=
  (zeroRows k X ∨ proportionalRows G k X) ∨
    (zeroRows k Xᵀ ∨ proportionalRows G k Xᵀ)

variable [Algebra ℚ F]

theorem off_dominant (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hn : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ T : ℝ, 0 < T ∧
      T < max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1)) ∧
      ∀ᶠ n : ℕ in atTop,
        (∑ X : Matrix (Fin n) (Fin n) ι,
          if (X.map a).rank + k ≤ n ∧
            ¬dominant {t | lawMultiplier w a t} k (X.map a)
          then ∏ i, ∏ j, w (X i j) else 0) ≤ T^n := by
  sorry


/-- Direct finite-product probability of the corank tail. -/
def weightedTail (a : ι → F) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) ι,
    if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0

/-- Direct finite-product probability of exact corank. -/
def exactMass (a : ι → F) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) ι,
    if (X.map a).rank + k = n then ∏ i, ∏ j, w (X i j) else 0

def rateBase (a : ι → F) (w : ι → ℝ) (k : ℕ) : ℝ :=
  max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1))

/-- The count uses the scalar symmetries of the original weighted alphabet. -/
def leadingMass (a : ι → F) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  2 * (n.choose k : ℝ) * (∑ i, if a i = 0 then w i else 0)^(k*n) +
    2 * (Set.ncard {t | lawMultiplier w a t} : ℝ)^k *
      (n.choose (k+1) : ℝ) * (∑ i, w i^(k+1))^n

/-- The complete two-term expansion for the tail and exact corank, with
one common positive exponential saving. No asymptotic input is a premise. -/
theorem multiplicative_asymptotics (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hn : ∃ i j, w i ≠ w j) (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
      |weightedTail a w k n - leadingMass a w k n| ≤
        (rateBase a w k)^n * Real.exp (-γ*n) ∧
      |exactMass a w k n - leadingMass a w k n| ≤
        (rateBase a w k)^n * Real.exp (-γ*n) := by
  sorry

end FiniteMath.Review.Multiplicative

