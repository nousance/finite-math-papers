module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

/-! # Pattern frequencies, and completions with the same null line

Companion to Paper 8, What makes a dense random regular digraph singular?, the lemma on patterns.
X is uniform among the binary tables of order n with all line sums a = pn, η ≤ p ≤ 1 - η, and H is the
binary entropy with the natural logarithm. An event is negligible if its probability is at most
exp(-nH - cn) for some c > 0 and all large n. Here c and the cutoff depend on η, h, γ only. -/

noncomputable section
namespace FiniteMath.Verification.SquaresPatterns
open Finset
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (X : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | X i j = true} = a) ∧ ∀ j, #{i | X i j = true} = c

/-- The rank deficiency D = m - rk X, with the rank over the reals. -/
def deficiency {m n : ℕ} (X : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).rank

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{X : Fin m → Fin n → Bool | Regular a c X ∧ E X} : ℝ) /
    #{X : Fin m → Fin n → Bool | Regular a c X}

/-- Some minor of order n - 2 of Z = X - p vanishes. -/
def MinorVanishes {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  ∃ r c : Fin (n - 2) ↪ Fin n, (Matrix.of fun i j => (if X (r i) (c j) then (1 : ℝ) else 0) - p).det = 0

/-- The event E: D = 1 and every minor of order n - 2 of Z is nonzero. -/
def Core {n : ℕ} (p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  deficiency X = 1 ∧ ¬ MinorVanishes p X
/-- The transposed table. -/
def transposed {n : ℕ} (X : Fin n → Fin n → Bool) : Fin n → Fin n → Bool := fun j i => X i j

/-- Among any h distinct rows every pattern has a frequency within γ of its value for independent
bits, which are one with probability p. -/
def TypicalRows {n : ℕ} (h : ℕ) (γ p : ℝ) (X : Fin n → Fin n → Bool) : Prop :=
  ∀ (ρ : Fin h ↪ Fin n) (t : Fin h → Bool),
    |(#{k | ∀ l, X (ρ l) k = t l} : ℝ) / n - ∏ l, if t l then p else 1 - p| ≤ γ

/-- The right null space over the reals. -/
def nullSpace {n : ℕ} (X : Fin n → Fin n → Bool) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (Matrix.of fun i j => if X i j then (1 : ℝ) else 0).mulVecLin

/-- For any three row positions every regular table with the same other rows and the same right null
line arises by a permutation of the three rows. -/
def OnlyPermutations {n : ℕ} (a : ℕ) (X : Fin n → Fin n → Bool) : Prop :=
  ∀ (ρ : Fin 3 ↪ Fin n) (Y : Fin n → Fin n → Bool), Regular a a Y → (∀ i, (∀ m, i ≠ ρ m) → Y i = X i) →
    nullSpace Y = nullSpace X → ∃ σ : Equiv.Perm (Fin 3), ∀ m, Y (ρ m) = X (ρ (σ m))

/-- It is negligible that the event E holds and some h distinct rows, or some h distinct columns, have
a pattern frequency that is off by more than γ. -/
theorem patterns {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (fun X => Core p X ∧ ¬ TypicalRows h γ p X) ≤
          Real.exp (-(n * Real.binEntropy p) - c * n) ∧
        pr n n a a (fun X => Core p X ∧ ¬ TypicalRows h γ p (transposed X)) ≤
          Real.exp (-(n * Real.binEntropy p) - c * n) := by
  sorry

/-- It is negligible that the event E holds and some other completion of three rows with the same
right null line is not a permutation of them. -/
theorem permutations {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ a : ℕ, (a : ℝ) = p * n →
      pr n n a a (fun X => Core p X ∧ ¬ OnlyPermutations a X) ≤
        Real.exp (-(n * Real.binEntropy p) - c * n) := by
  sorry

end FiniteMath.Verification.SquaresPatterns
