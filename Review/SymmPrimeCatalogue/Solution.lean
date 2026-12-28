module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmRectProof.Naming

@[expose] public section

/-! # Naming two sets at one adaptive prime

Paper 11, earlier versions of Proposition D.3 and the naming conclusions of Theorem 10.7.
Each pair uses a prime from a finite list. Assume bounded-torsion Freiman-Ruzsa at every prime. -/

noncomputable section
namespace FiniteMath.Verification.SymmPrimeCatalogue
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

/-- Reduction modulo `p`. -/
def red (p t : ℕ) (y : Fin t → ℤ) : Fin t → ZMod p := fun i => (y i : ZMod p)

/-- The direction `D_(X,p)`: the span of `X - X` modulo `p`. -/
def direction (p : ℕ) {t : ℕ} (X : Finset (Fin t → ℤ)) : Submodule (ZMod p) (Fin t → ZMod p) :=
  Submodule.span (ZMod p) {v | ∃ x ∈ X, ∃ y ∈ X, v = red p t x - red p t y}

/-- A set of points of the cube `{0,1}^t`. -/
def InCube {t : ℕ} (X : Finset (Fin t → ℤ)) : Prop := ∀ x ∈ X, ∀ i, x i = 0 ∨ x i = 1

/-- Adaptive variant of Proposition D.3. The list `P`, families `𝒮 q t` and `t₁` depend on `τ` and
`Q₀` only, and both names are taken at the same prime. -/
theorem adaptive_catalogue (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (τ Q₀ : ℝ)
    (τ0 : 0 < τ) (τ1 : τ < 1/10) (hQ : 3 ≤ Q₀) :
    ∃ P : Finset ℕ, (∀ q ∈ P, q.Prime ∧ Q₀ < q) ∧
      ∃ (𝒮 : (q t : ℕ) → Finset (Submodule (ZMod q) (Fin t → ZMod q))) (t₁ : ℕ), ∀ t : ℕ, t₁ ≤ t →
        (∀ q ∈ P, ((𝒮 q t).card : ℝ) ≤ (2:ℝ)^(τ*t^2)) ∧
        ∀ X Y : Finset (Fin t → ℤ), X.Nonempty → Y.Nonempty → InCube X → InCube Y →
          ∃ q ∈ P, ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ S ∈ 𝒮 q t, ∃ S' ∈ 𝒮 q t, X'.Nonempty ∧ Y'.Nonempty ∧
            (2:ℝ)^(-(τ*t)) * X.card ≤ X'.card ∧ (2:ℝ)^(-(τ*t)) * Y.card ≤ Y'.card ∧
            direction q X' ≤ S ∧ direction q Y' ≤ S' ∧
            (finrank (ZMod q) S : ℝ) - finrank (ZMod q) (direction q X') ≤ τ*t/2 ∧
            (finrank (ZMod q) S' : ℝ) - finrank (ZMod q) (direction q Y') ≤ τ*t/2 := by
  exact FiniteMath.SymmAdapt.adaptive hFR τ Q₀ τ0 τ1 hQ

/-- Inner naming at an adaptive prime, an earlier variant of the conclusion of Theorem 10.7. -/
theorem adaptive_naming (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ P : Finset ℕ, (∀ q ∈ P, q.Prime) ∧
      ∃ (𝒮 : (q t : ℕ) → Finset (Submodule (ZMod q) (Fin t → ZMod q))) (t₁ : ℕ), ∀ t : ℕ, t₁ ≤ t →
        (∀ q ∈ P, ((𝒮 q t).card : ℝ) ≤ (2:ℝ)^(ε*t^2)) ∧
        ∀ X Y : Finset (Fin t → ℤ), X.Nonempty → Y.Nonempty → InCube X → InCube Y →
          ∃ q ∈ P, ∃ S ∈ 𝒮 q t, ∃ S' ∈ 𝒮 q t,
            (Real.logb 2 X.card - ε*t ≤ finrank (ZMod q) S ∧
              (finrank (ZMod q) S : ℝ) -
                finrank (ZMod q) (S ⊓ direction q X : Submodule (ZMod q) _) ≤ ε*t) ∧
            (Real.logb 2 Y.card - ε*t ≤ finrank (ZMod q) S' ∧
              (finrank (ZMod q) S' : ℝ) -
                finrank (ZMod q) (S' ⊓ direction q Y : Submodule (ZMod q) _) ≤ ε*t) := by
  exact FiniteMath.SymmAdapt.naming hFR ε ε0

/-- Trade naming at an adaptive prime, an earlier variant of the conclusion of Theorem 10.7.
Both names in Definition 10.4 use a single prime from the list. -/
theorem adaptive_trade (hFR : ∀ p : ℕ, p.Prime → ∃ C, FreimanRuzsa p C) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ P : Finset ℕ, (∀ q ∈ P, q.Prime) ∧
      ∃ (𝒮 : (q t : ℕ) → Finset (Submodule (ZMod q) (Fin t → ZMod q))) (t₁ : ℕ), ∀ t : ℕ, t₁ ≤ t →
        (∀ q ∈ P, ((𝒮 q t).card : ℝ) ≤ (2:ℝ)^(ε*t^2)) ∧
        ∀ X Y : Finset (Fin t → ℤ), X.Nonempty → Y.Nonempty → InCube X → InCube Y →
          ∀ σ : ℝ, (2:ℝ)^σ ≤ X.card → (2:ℝ)^σ ≤ Y.card →
          ∃ q ∈ P, ∃ S₁ ∈ 𝒮 q t, ∃ S₂ ∈ 𝒮 q t, ∀ e₁ e₂ : ℝ,
            e₁ = finrank (ZMod q) S₁ - finrank (ZMod q) (S₁ ⊓ direction q X : Submodule (ZMod q) _) →
            e₂ = finrank (ZMod q) S₂ - finrank (ZMod q) (S₂ ⊓ direction q Y : Submodule (ZMod q) _) →
            σ - ε*t ≤ min (finrank (ZMod q) S₁ : ℝ) (finrank (ZMod q) S₂) - 2*(e₁ + e₂) := by
  obtain ⟨P, hP, 𝒮, t₁, H⟩ := adaptive_naming hFR (ε/5) (by positivity)
  refine ⟨P, hP, 𝒮, t₁, fun t ht => ⟨fun q hq => ((H t ht).1 q hq).trans ?_, ?_⟩⟩
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr; linarith)
  intro X Y hX hY h1 h2 σ hσ hσ'
  obtain ⟨q, hq, S, s1, S', s2, ⟨a1, a2⟩, ⟨b1, b2⟩⟩ := (H t ht).2 X Y hX hY h1 h2
  have lx : σ ≤ Real.logb 2 X.card := by
    rwa [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hX.card_pos)]
  have ly : σ ≤ Real.logb 2 Y.card := by
    rwa [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hY.card_pos)]
  refine ⟨q, hq, S, s1, S', s2, fun e₁ e₂ h3 h4 => ?_⟩
  rw [← h3] at a2
  rw [← h4] at b2
  have : σ - ε/5*t ≤ min (finrank (ZMod q) S : ℝ) (finrank (ZMod q) S') :=
    le_min (by linarith) (by linarith)
  linarith

end FiniteMath.Verification.SymmPrimeCatalogue
