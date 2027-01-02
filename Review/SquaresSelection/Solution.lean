module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.GCD
public import Review.SquaresSharpProof.Select

@[expose] public section

/-! # The remaining arithmetic input

Companion to Paper 8, What makes a dense random regular digraph singular?, Lemma 3.3. X is uniform
among the binary tables of order n with all line sums d = pn, η ≤ p ≤ 1 - η with 0 < η ≤ 1/2, H is
the binary entropy with the natural logarithm and l = log n. An event is negligible if its
probability is at most exp(-nH - cn) for some c > 0 and all large n. -/

noncomputable section
namespace FiniteMath.Verification.SquaresSelection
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

/-- For every pair i ≠ j all but at most C √n l^21 positions k distinct from both satisfy (third):
the greatest common divisor g of a_i - a_j and a_i - a_k has log g ≤ √n. -/
def ThirdRows {n : ℕ} (C : ℝ) (a : Fin n → ℤ) : Prop :=
  ∀ i j, i ≠ j →
    (#{k | k ≠ i ∧ k ≠ j ∧ ¬ Real.log (Int.gcd (a i - a j) (a i - a k)) ≤ Real.sqrt n} : ℝ) ≤
      C * (Real.sqrt n * Real.log n ^ 21)

/-- Lemma 3.3: outside a negligible event on E, for every pair i ≠ j all but O(√n l^21) positions k
satisfy (third). The constant does not depend on the density. -/
theorem selection_left :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ d : ℕ, (d : ℝ) = p * n →
        pr n n d d (fun X => Core p X ∧ ∃ a, Rel X a ∧ ¬ ThirdRows C a) ≤
          Real.exp (-(n * Real.binEntropy p) - c * n) := by
  refine ⟨5, by norm_num, fun η hη hη1 => ?_⟩
  obtain ⟨c, c0, n₀, h⟩ := SquaresSh.few_rare hη hη1
  refine ⟨c, c0, n₀, fun n hn p p1 p2 d hd => le_trans (MarginPairs.pr_mono fun X _ hX => ?_) (h n hn p p1 p2 d hd)⟩
  obtain ⟨core, a, ha, hv⟩ := hX
  refine ⟨core, a, ha, fun hf => hv ?_⟩
  intro i j ij
  simp only [not_le]
  exact hf i j ij

/-- Lemma 3.3 on the right: the same for the vector b of the transposed table. -/
theorem selection_right :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ d : ℕ, (d : ℝ) = p * n →
        pr n n d d (fun X => Core p X ∧ ∃ b, Rel (fun i j => X j i) b ∧ ¬ ThirdRows C b) ≤
          Real.exp (-(n * Real.binEntropy p) - c * n) := by
  refine ⟨5, by norm_num, fun η hη hη1 => ?_⟩
  obtain ⟨c, c0, n₀, h⟩ := SquaresSh.few_right hη hη1
  refine ⟨c, c0, n₀, fun n hn p p1 p2 d hd => le_trans (MarginPairs.pr_mono fun X _ hX => ?_) (h n hn p p1 p2 d hd)⟩
  obtain ⟨core, a, ha, hv⟩ := hX
  refine ⟨core, a, ha, fun hf => hv ?_⟩
  intro i j ij
  simp only [not_le]
  exact hf i j ij

end FiniteMath.Verification.SquaresSelection
