module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.SymmCountSamplingProof.Closure

@[expose] public section

/-! # An exact zero rectangle for tests of small rank

Paper 11, the scalar and group cases of Lemma 6.4. Rows `x` test
column labels `w y`. A set `E` of marked zeros has density at least `a`. -/

noncomputable section
namespace FiniteMath.Verification.SymmCountSampling
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The sampling fact for linear tests in dimension at most `r`. -/
theorem linear_sample {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (w : Y → V) (φ : X → V →ₗ[K] K) (r : ℕ) (hr : Module.finrank K V ≤ r)
    (E : Finset (X × Y)) (hE : ∀ p ∈ E, φ p.1 (w p.2) = 0) (a ε : ℝ) (hε : 0 < ε) (ha : ε < a/3)
    (hX : 0 < Fintype.card X) (hY : 0 < Fintype.card Y)
    (hd : a * (Fintype.card X * Fintype.card Y) ≤ E.card) :
    ∃ (X' : Finset X) (Y' : Finset Y),
      ε * (a-ε)^⌈2*r/ε⌉₊ / 2 * Fintype.card X ≤ X'.card ∧ (a-2*ε) * Fintype.card Y ≤ Y'.card ∧
      (∀ x ∈ X', ∀ y ∈ Y', φ x (w y) = 0) ∧
      (a-2*ε) * (X'.card * Y'.card) ≤ ((E.filter fun p => p.1 ∈ X' ∧ p.2 ∈ Y').card : ℝ) := by
  classical
  obtain ⟨X', Y', h1, h2, h3, h4⟩ := FiniteMath.SymmCount.linear_sample w φ r hr E hE a ε hε ha hX hY hd
  exact ⟨X', Y', h1, h2, h3, by convert h4⟩

/-- The sampling fact for homomorphisms on a finite abelian `p`-group with `r` generators. -/
theorem group_sample {p : ℕ} [Fact p.Prime] {V A : Type} [AddCommGroup V] [Finite V] [AddCommGroup A]
    (k : ℕ) (hk : ∀ x : V, p^k • x = 0) (s : Finset V) (hs : AddSubgroup.closure (s : Set V) = ⊤)
    (r : ℕ) (hr : s.card ≤ r) (w : Y → V) (φ : X → V →+ A)
    (E : Finset (X × Y)) (hE : ∀ q ∈ E, φ q.1 (w q.2) = 0) (a ε : ℝ) (hε : 0 < ε) (ha : ε < a/3)
    (hX : 0 < Fintype.card X) (hY : 0 < Fintype.card Y)
    (hd : a * (Fintype.card X * Fintype.card Y) ≤ E.card) :
    ∃ (X' : Finset X) (Y' : Finset Y),
      ε * (a-ε)^⌈2*r/ε⌉₊ / 2 * Fintype.card X ≤ X'.card ∧ (a-2*ε) * Fintype.card Y ≤ Y'.card ∧
      (∀ x ∈ X', ∀ y ∈ Y', φ x (w y) = 0) ∧
      (a-2*ε) * (X'.card * Y'.card) ≤ ((E.filter fun q => q.1 ∈ X' ∧ q.2 ∈ Y').card : ℝ) := by
  classical
  obtain ⟨X', Y', h1, h2, h3, h4⟩ := FiniteMath.SymmCount.group_sample (p := p) k hk s hs r hr w φ E hE
    a ε hε ha hX hY hd
  exact ⟨X', Y', h1, h2, h3, by convert h4⟩

end FiniteMath.Verification.SymmCountSampling
