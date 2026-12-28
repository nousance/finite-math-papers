module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Review.SymmCountCharacterProof.Sample

@[expose] public section

/-! # A biased character pairing forces a small group

Paper 11, the first bound of Corollary 6.2. The two samples are finite spaces `I`, `J` with
laws `P`, `Q`, and the labels are elements and characters of `G`. The
bounded-torsion Freiman-Ruzsa theorem at the prime `p` is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmCountCharacter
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

/-- The law modulo `p G` is `K`-spread and has affine span `G / p G`: a coset of a subgroup
`H` containing `p G`, of index `p^c`, has mass at most `2^(-c/K)`. -/
def SpreadMod {G : Type} [AddCommGroup G] [Fintype G] (p : ℕ) (K : ℝ) (μ : G → ℝ) : Prop :=
  ∀ (H : AddSubgroup G), (∀ x, p • x ∈ H) → ∀ x : G,
    ∑ y ∈ univ.filter (fun y => y - x ∈ H), μ y ≤ (2:ℝ)^(-(Real.logb p H.index) / K)

/-- The law of a label. -/
def labelLaw {I X : Type} [Fintype I] (a : I → X) (P : I → ℝ) (z : X) : ℝ :=
  ∑ i ∈ univ.filter (fun i => a i = z), P i

/-- Character bias at least `γ`, with phases of modulus at most one on both sample spaces,
bounds the order of a group of exponent dividing `q = p^k`. -/
theorem character_bias (p : ℕ) [Fact p.Prime] (C : ℕ) (hFR : FreimanRuzsa p C) :
    ∃ c : ℕ, ∀ K : ℝ, 1 ≤ K → ∀ (k : ℕ) (G : Type) [AddCommGroup G] [Fintype G],
      (∀ x : G, p^k • x = 0) →
      ∀ (I J : Type) [Fintype I] [Fintype J] (P : I → ℝ) (Q : J → ℝ),
      (∀ i, 0 ≤ P i) → ∑ i, P i = 1 → (∀ j, 0 ≤ Q j) → ∑ j, Q j = 1 →
      ∀ (a : I → G) (b : J → AddChar G ℂ),
      SpreadMod p K (labelLaw a P) → SpreadMod p K (labelLaw b Q) →
      ∀ (f : I → ℂ) (g : J → ℂ), (∀ i, ‖f i‖ ≤ 1) → (∀ j, ‖g j‖ ≤ 1) →
      ∀ γ : ℝ, 0 < γ → γ ≤ ‖∑ i, ∑ j, (P i : ℂ) * Q j * (f i * g j * b j (a i))‖ →
      Real.logb 2 (Fintype.card G) ≤
        4 * ((2*K)^(2*c) * ((p:ℝ)^k)^(2*c) * Real.logb 2 (1/γ) + k * (2*K)^c) := by
  exact FiniteMath.SymmCount.character_bias_sample p C hFR

end FiniteMath.Verification.SymmCountCharacter
