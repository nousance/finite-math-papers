module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Review.SquaresSharpProof.Maxima

@[expose] public section

/-! # The price of large classes

Companion to Paper 8, What makes a dense random regular digraph singular?, Proposition 4.2. X is uniform
among the binary tables of order n with all line sums d = pn, η ≤ p ≤ 1 - η with 0 < η ≤ 1/2, H is
the binary entropy with the natural logarithm and l = log n. An event is negligible if its
probability is at most exp(-nH - cn) for some c > 0 and all large n. -/

noncomputable section
namespace FiniteMath.Verification.SquaresCrowding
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

/-- The exponents e for which some residue class modulo P^e contains at least r positions of a. -/
def Exponents {n : ℕ} (a : Fin n → ℤ) (r P : ℕ) : Set ℕ :=
  {e | ∃ c : ℤ, r ≤ #{i | (P : ℤ) ^ e ∣ a i - c}}

/-- Q_P(r), the largest power of P for which some residue class of a contains at least r positions.
It is one if no positive power qualifies. -/
def Q {n : ℕ} (a : Fin n → ℤ) (r P : ℕ) : ℕ := P ^ sSup (Exponents a r P)

/-- V_r = n l^8 / r. -/
def V (n r : ℕ) : ℝ := n * Real.log n ^ 8 / r

/-- The least class size r₀ = ⌈l^20⌉. -/
def r₀ (n : ℕ) : ℕ := ⌈Real.log n ^ 20⌉₊

/-- The bound (product) for the size r: the maxima exist, only finitely many exceed one, and
∑_P log Q_P(r) ≤ V_r (1 + log V_r), summed over all primes P. -/
def Product {n : ℕ} (a : Fin n → ℤ) (r : ℕ) : Prop :=
  (∀ P : ℕ, P.Prime → IsGreatest (Exponents a r P) (sSup (Exponents a r P))) ∧
  {P : ℕ | P.Prime ∧ 1 < Q a r P}.Finite ∧
  ∑ᶠ P ∈ {P : ℕ | P.Prime}, Real.log (Q a r P) ≤ V n r * (1 + Real.log (V n r))

/-- Proposition 4.2: outside a negligible event on E, the bound (product) holds for all
r = r₀, 2 r₀, 4 r₀, ... up to n. -/
theorem crowding {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ d : ℕ, (d : ℝ) = p * n →
      pr n n d d (fun X => Core p X ∧ ∃ a, Rel X a ∧ ∃ t : ℕ, r₀ n * 2 ^ t ≤ n ∧ ¬ Product a (r₀ n * 2 ^ t)) ≤
        Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨c, c0, n₀, h⟩ := SquaresSh.crowd_answer hη hη1
  refine ⟨c, c0, n₀, fun n hn p p1 p2 d hd => le_trans (MarginPairs.pr_mono fun X _ hX => ?_) (h n hn p p1 p2 d hd)⟩
  obtain ⟨core, a, ha, t, ht, hv⟩ := hX
  exact ⟨core, a, ha, r₀ n * 2 ^ t, Nat.le_mul_of_pos_right _ (by positivity), ht, hv⟩

end FiniteMath.Verification.SquaresCrowding
