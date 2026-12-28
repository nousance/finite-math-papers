module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmRectProof.Deduct

@[expose] public section

/-! # The finite-prime deduction

Paper 11, Appendix E. We use an adaptive prime in Lemma E.1 and omit the strict saving in
Theorem E.2. We derive the summed upper bound after Proposition E.5 assuming the bounded-torsion
Freiman-Ruzsa theorem at every prime. -/

noncomputable section
namespace FiniteMath.Verification.SymmDeduction
open Finset Module Matrix
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

def rational {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good {n : ℕ} (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

/-- Symmetric 0/1 matrices of order `n` and rank `t`, or at most `t`. -/
def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

abbrev Cube (s : ℕ) := Fin s → Bool

def value {s : ℕ} (x : Cube s) : Fin s → ℚ := fun i => if x i then 1 else 0

/-- Two columns are compatible if the entry they determine is 0 or 1. -/
def Compatible {s : ℕ} (U : Board s) (x y : Cube s) : Prop :=
  value x ⬝ᵥ (rational U)⁻¹.mulVec (value y) = 0 ∨
    value x ⬝ᵥ (rational U)⁻¹.mulVec (value y) = 1

/-- Symmetric 0/1 matrices invertible over the rationals, free diagonal. -/
def pivots (s : ℕ) : Finset (Board s) :=
  univ.filter fun U => Good U false ∧ IsUnit (rational U)

/-- The points of `X` compatible with more than `2^(-L) |X|` points of `X`. -/
def heavy {s : ℕ} (U : Board s) (L : ℕ) (X : Finset (Cube s)) : Finset (Cube s) :=
  X.filter fun y => (2:ℝ)⁻¹ ^ L * X.card < ((X.filter fun x => Compatible U x y).card : ℝ)

/-- `H(U)`, the largest size of a heavy set. -/
def heavyMax {s : ℕ} (U : Board s) (L : ℕ) : ℕ :=
  (univ : Finset (Finset (Cube s))).sup fun X => (heavy U L X).card

/-- Reduction modulo `p`. -/
def red (p t : ℕ) (y : Fin t → ℤ) : Fin t → ZMod p := fun i => (y i : ZMod p)

/-- The direction `D_(X,p)`: the span of `X - X` modulo `p`. -/
def direction (p : ℕ) {t : ℕ} (X : Finset (Fin t → ℤ)) : Submodule (ZMod p) (Fin t → ZMod p) :=
  Submodule.span (ZMod p) {v | ∃ x ∈ X, ∃ y ∈ X, v = red p t x - red p t y}

/-- Parameters for the adaptive variant of Appendix E.1: `L = ⌈1/τ⌉`, `δ = 2^(-L-1)` and
`Q₀ = max(⌈4/δ⌉+1, 2^(2+4/τ), 3)`. -/
def bigL (τ : ℝ) : ℕ := ⌈1/τ⌉₊
def delta (τ : ℝ) : ℝ := (2:ℝ)^(-((bigL τ:ℝ)+1))
def Qzero (τ : ℝ) : ℝ := max (⌈4/delta τ⌉₊+1) (max ((2:ℝ)^(2+4/τ)) 3)

/-- The list `P` of primes above `Q₀` and the families `𝒮 q t`, `t ≥ t₁`, in the adaptive variant
of Proposition D.3, before enlargement by truncations. -/
def IsCatalogue (τ Q₀ : ℝ) (P : Finset ℕ)
    (𝒮 : (q t : ℕ) → Finset (Submodule (ZMod q) (Fin t → ZMod q))) (t₁ : ℕ) : Prop :=
  (∀ q ∈ P, q.Prime ∧ Q₀ < q) ∧ ∀ t : ℕ, t₁ ≤ t →
    (∀ q ∈ P, ((𝒮 q t).card : ℝ) ≤ (2:ℝ)^(τ*t^2)) ∧
    ∀ X Y : Finset (Fin t → ℤ), X.Nonempty → Y.Nonempty →
      (∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1) → (∀ y ∈ Y, ∀ i, y i = 0 ∨ y i = 1) →
      ∃ q ∈ P, ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ S ∈ 𝒮 q t, ∃ S' ∈ 𝒮 q t, X'.Nonempty ∧ Y'.Nonempty ∧
        (2:ℝ)^(-(τ*t)) * X.card ≤ X'.card ∧ (2:ℝ)^(-(τ*t)) * Y.card ≤ Y'.card ∧
        direction q X' ≤ S ∧ direction q Y' ≤ S' ∧
        (finrank (ZMod q) S : ℝ) - finrank (ZMod q) (direction q X') ≤ τ*t/2 ∧
        (finrank (ZMod q) S' : ℝ) - finrank (ZMod q) (direction q Y') ≤ τ*t/2

/-- The pivot modulo `q`. -/
def modular (q : ℕ) {s : ℕ} (U : Board s) : Matrix (Fin s) (Fin s) (ZMod q) :=
  Matrix.of fun i j => if U i j then 1 else 0

/-- The columns of `Λ` are a basis of `S`. -/
def IsBasis {q s m : ℕ} (Λ : Matrix (Fin s) (Fin m) (ZMod q))
    (S : Submodule (ZMod q) (Fin s → ZMod q)) : Prop :=
  LinearIndependent (ZMod q) Λ.col ∧ Submodule.span (ZMod q) (Set.range Λ.col) = S

/-- The level `⌊min(log₂ H(U), s/2)⌋` of a pivot. -/
def level {s : ℕ} (U : Board s) (L : ℕ) : ℕ := ⌊min (Real.logb 2 (heavyMax U L)) ((s:ℝ)/2)⌋₊

/-- Existence of the lists and catalogues for the adaptive variant of Proposition D.3. -/
theorem catalogue_exists (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (τ : ℝ) (τ0 : 0 < τ)
    (τ1 : τ < 1/10) : ∃ P 𝒮 t₁, IsCatalogue τ (Qzero τ) P 𝒮 t₁ := by
  exact FiniteMath.SymmDeduct.exists_catalogue hFR τ τ0 τ1

/-- Adaptive variant of Lemma E.1, with `h = log₂ H(U)`. -/
theorem heavy_witness (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (τ : ℝ) (τ0 : 0 < τ)
    (τ1 : τ < 1/10) (P : Finset ℕ)
    (𝒮 : (q t : ℕ) → Finset (Submodule (ZMod q) (Fin t → ZMod q))) (t₁ : ℕ)
    (hcat : IsCatalogue τ (Qzero τ) P 𝒮 t₁) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ U ∈ pivots s, ∀ h : ℝ, h = Real.logb 2 (heavyMax U (bigL τ)) →
      h ≤ s/2 + τ*s ∧
      ∃ q ∈ P, ∃ SX ∈ 𝒮 q s, ∃ SY ∈ 𝒮 q s,
        h - 2*τ*s ≤ finrank (ZMod q) SX ∧ h - 2*τ*s ≤ finrank (ZMod q) SY ∧
        ∀ (m k : ℕ) (ΛX : Matrix (Fin s) (Fin m) (ZMod q)) (ΛY : Matrix (Fin s) (Fin k) (ZMod q)),
          IsBasis ΛX SX → IsBasis ΛY SY →
          (fromBlocks (modular q U) ΛY ΛXᵀ 0).rank ≤ s + ⌊τ*s⌋₊ := by
  obtain ⟨s₀, -, H⟩ := FiniteMath.SymmDeduct.witness hFR τ (Qzero τ) τ0 (bigL τ)
    (FiniteMath.SymmDeduct.bigL_pos τ0) (FiniteMath.SymmDeduct.Qzero_gt τ) P 𝒮 t₁ hcat
  refine ⟨s₀, fun s hs U hU h hh => ?_⟩
  obtain ⟨h1, q, hq, S, hS, S', hS', h2, h3, h4⟩ := H s hs U hU
  rw [hh]
  refine ⟨h1, q, hq, S, hS, S', hS', h2, h3, fun m k Λ Λ' b b' => ?_⟩
  have : Fact q.Prime := ⟨(hcat.1 q hq).1⟩
  have h5 := h4 m k Λ Λ' (fun j => b.2 ▸ Submodule.subset_span ⟨j, rfl⟩)
    (fun j => b'.2 ▸ Submodule.subset_span ⟨j, rfl⟩)
  rwa [FiniteMath.SymmDeduct.entries_eq] at h5

/-- Weaker forms of Theorem E.2 at each level and cumulatively, with cumulative error `5 τ s²`. -/
theorem chord_bound (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (τ : ℝ) (τ0 : 0 < τ)
    (τ1 : τ < 1/10) :
    (∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ j : ℕ, 2*j ≤ s →
      (((pivots s).filter fun U => level U (bigL τ) = j).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - j*s/4 + 4*τ*(s:ℝ)^2 + τ*s)) ∧
    ∃ s₁ : ℕ, ∀ s : ℕ, s₁ ≤ s → ∀ h : ℝ, 0 ≤ h →
      (((pivots s).filter fun U => (2:ℝ)^h ≤ heavyMax U (bigL τ)).card : ℝ) ≤
        (2:ℝ)^((s:ℝ)^2/2 - h*s/4 + 5*τ*(s:ℝ)^2) := by
  refine ⟨?_, FiniteMath.SymmDeduct.cumulative hFR τ τ0 τ1⟩
  obtain ⟨s₀, H⟩ := FiniteMath.SymmDeduct.chord hFR τ τ0 τ1
  exact ⟨s₀, fun s hs => (H s hs).2⟩

/-- Sum after Proposition E.5 for both diagonal conventions. `A` depends on `τ` only. -/
theorem summed_levels (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (τ : ℝ) (τ0 : 0 < τ)
    (τ1 : τ < 1/10) :
    ∃ A : ℝ, ∀ n t : ℕ, t ≤ n → ∀ hollow : Bool,
      Real.logb 2 (family n t hollow false).card ≤
        max ((t:ℝ)^2/2) (3*(t:ℝ)^2/8 + ((n:ℝ)-t)*t/2) + 5*τ*n*t + A*n := by
  exact FiniteMath.SymmDeduct.deduction hFR τ τ0 τ1

end FiniteMath.Verification.SymmDeduction
