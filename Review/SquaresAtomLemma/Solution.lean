module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.ValMinAbs
public import Review.SquaresSharpProof.AtomRate

@[expose] public section

/-! # If a modular sum is too concentrated

Companion to Paper 8, What makes a dense random regular digraph singular?, Lemma 4.1. X is uniform
among the binary tables of order n with all line sums d = pn, η ≤ p ≤ 1 - η with 0 < η ≤ 1/2, and
H is the binary entropy with the natural logarithm. The scales are l = log n, A = n / l^10 and
κ = η/8. An event is negligible if its probability is at most exp(-nH - cn) for some c > 0 and all
large n. -/

noncomputable section
namespace FiniteMath.Verification.SquaresAtomLemma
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

/-- A bit as an integer. -/
def bi (b : Bool) : ℤ := if b then 1 else 0

/-- The integer vector a has a constant image under the transpose of X, and only the divisors of
one divide all its differences. -/
def Rel {n : ℕ} (X : Fin n → Fin n → Bool) (a : Fin n → ℤ) : Prop :=
  (∃ c : ℤ, ∀ k, ∑ l, a l * bi (X l k) = c) ∧ ∀ m : ℤ, (∀ l l', m ∣ a l - a l') → m ∣ 1

/-- The distance of x / q to the nearest integer, for a residue x modulo q. -/
def dist {q : ℕ} (x : ZMod q) : ℝ := |(x.valMinAbs : ℝ)| / q

/-- The energy maximum T(v): the largest over b of the mean over the frequencies z of
exp(-κ ∑ᵢ ‖z (vᵢ - v_b) / q‖²). -/
def T {n q : ℕ} [NeZero q] (κ : ℝ) (v : Fin n → ZMod q) : ℝ :=
  ⨆ b, 1 / q * ∑ z : ZMod q, Real.exp (-κ * ∑ i, dist (z * (v i - v b)) ^ 2)

/-- The bound (anti): T(a mod q) ≤ max(2/q, exp(-2A)) for every integer q ≥ 2, with A = n / l^10. -/
def Anti {n : ℕ} (κ : ℝ) (a : Fin n → ℤ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ _ : NeZero q, T κ (fun i => (a i : ZMod q)) ≤ max (2 / (q : ℝ)) (Real.exp (-(2 * (n / Real.log n ^ 10))))

/-- Lemma 4.1: outside a negligible event on E, the bound (anti) holds simultaneously for every
integer q ≥ 2, for every vector a as in Section 2 (it is unique up to sign and translation). -/
theorem atom_lemma {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ d : ℕ, (d : ℝ) = p * n →
      pr n n d d (fun X => Core p X ∧ ∃ a, Rel X a ∧ ¬ Anti (η / 8) a) ≤
        Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨c, c0, n₀, h⟩ := SquaresSh.atom_rare hη hη1
  refine ⟨c, c0, n₀, fun n hn p p1 p2 d hd => le_trans (MarginPairs.pr_mono fun X _ hX => ?_) (h n hn p p1 p2 d hd)⟩
  obtain ⟨core, a, ha, hv⟩ := hX
  refine ⟨core, a, ha, ?_⟩
  unfold Anti at hv
  push Not at hv
  obtain ⟨q, -, hq, h⟩ := hv
  exact ⟨q, hq, (le_max_left _ _).trans_lt h, (le_max_right _ _).trans_lt h⟩

end FiniteMath.Verification.SquaresAtomLemma
