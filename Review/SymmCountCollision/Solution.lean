module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmCountCollisionProof.Collision

@[expose] public section

/-! # Balog-Szemerédi-Gowers, heavy cosets and collision growth

Paper 11, Section 5.2, including the uniform dependence on `θ` in Proposition 5.3.
The binary entropy `H₂` of a law is minus the logarithm of `collide`.
The bounded-torsion Freiman-Ruzsa theorem is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmCountCollision
open Finset Module
open scoped Classical Pointwise

/-- Pairs in `A` with difference `x`. -/
def reps {G : Type} [AddCommGroup G] (A : Finset G) (x : G) : Finset (G × G) :=
  (A ×ˢ A).filter fun p => p.1 - p.2 = x

/-- The additive energy, the number of quadruples in `A` with `a - b = c - d`. -/
def energy {G : Type} [AddCommGroup G] (A : Finset G) : ℕ := ∑ x ∈ A - A, (reps A x).card ^ 2

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- A probability law. -/
structure IsLaw {G : Type} [Fintype G] (μ : G → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1

/-- The law of an independent sum. -/
def conv {G : Type} [AddCommGroup G] [Fintype G] (f g : G → ℝ) (z : G) : ℝ :=
  ∑ x, f x * g (z - x)

/-- The probability that two independent draws agree. -/
def collide {G : Type} [Fintype G] (f : G → ℝ) : ℝ := ∑ x, f x ^ 2

/-- The law of a sum of `m` independent copies. -/
def sumLaw {G : Type} [AddCommGroup G] [Fintype G] (μ : G → ℝ) : ℕ → G → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | m+1 => conv μ (sumLaw μ m)

/-- A law is `K`-spread, with the whole space as affine span, if an affine subspace of
codimension `c` has mass at most `2^(-c/K)`. -/
def Spread (p : ℕ) [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    (K : ℝ) (μ : W → ℝ) : Prop :=
  ∀ (H : Submodule (ZMod p) W) (x : W),
    ∑ y ∈ univ.filter (fun y => y - x ∈ H), μ y ≤ (2:ℝ)^(-(finrank (ZMod p) (W ⧸ H) : ℝ) / K)

theorem IsLaw.toProof {G : Type} [Fintype G] {μ : G → ℝ} (h : IsLaw μ) :
    FiniteMath.SymmCount.IsLaw μ := ⟨h.nonneg, h.total⟩

theorem sumLaw_eq {G : Type} [AddCommGroup G] [Fintype G] (μ : G → ℝ) (m : ℕ) :
    sumLaw μ m = FiniteMath.SymmCount.sumLaw μ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change conv μ (sumLaw μ m) = _
    rw [ih]; rfl

/-- Large energy gives a large subset with a small difference set. The powers of `R`
and the constants differ from the cited version, which does not matter below. -/
theorem bsg {G : Type} [AddCommGroup G] (A : Finset G) (hA : A.Nonempty) (R : ℝ) (hR : 1 ≤ R)
    (hE : (A.card:ℝ)^3 / R ≤ energy A) :
    ∃ B ⊆ A, (A.card:ℝ) / (8*R) ≤ B.card ∧ ((B - B).card : ℝ) ≤ 2^25 * R^10 * B.card := by
  exact FiniteMath.SymmCount.bsg A hA R hR hE

/-- The lemma "slow growth gives a heavy coset", with `C_p = 467 C + 32`. -/
theorem slow {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    {C : ℕ} (hFR : FreimanRuzsa p C) (μ : W → ℝ) (hμ : IsLaw μ)
    (h D η : ℝ) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (h1 : collide μ ≤ (2:ℝ)^(D-h)) (h2 : (2:ℝ)^(-(h+η)) ≤ collide (conv μ μ)) :
    ∃ (H : Submodule (ZMod p) W) (x : W), (Nat.card H : ℝ) ≤ (2:ℝ)^(h+3*(D+η+8)) ∧
      (2:ℝ)^(-((467*C+32) * (D+η+8))) ≤ ∑ y ∈ univ.filter (fun y => y - x ∈ H), μ y := by
  exact FiniteMath.SymmCount.slow hFR μ hμ.toProof h D η hD hη h1 h2

/-- Collision growth. The number `m = 2^j` of summands is at most `(2K/θ)^c`, where `c`
depends only on `p` and on the exponent in the Freiman-Ruzsa theorem, and then
`H₂(mX) ≥ (1-θ) d log₂ p - 8m`. -/
theorem collision_growth (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FreimanRuzsa p C) :
    ∃ c : ℕ, ∀ K θ : ℝ, 1 ≤ K → 0 < θ → θ < 1 → ∃ j : ℕ, (2:ℝ)^j ≤ (2*K/θ)^c ∧
      ∀ (W : Type) [AddCommGroup W] [Module (ZMod p) W] [Fintype W] (μ : W → ℝ),
        IsLaw μ → Spread p K μ →
        collide (sumLaw μ (2^j)) ≤
          (2:ℝ)^(8*(2:ℝ)^j - (1-θ) * (finrank (ZMod p) W * Real.logb 2 p)) := by
  obtain ⟨c, hc⟩ := FiniteMath.SymmCount.collision_growth p C hFR
  refine ⟨c, fun K θ h1 h2 h3 => ?_⟩
  obtain ⟨j, hj, h⟩ := hc K θ h1 h2 h3
  refine ⟨j, hj, fun W _ _ _ μ hμ hs => ?_⟩
  rw [sumLaw_eq]
  exact h W μ hμ.toProof hs

end FiniteMath.Verification.SymmCountCollision
