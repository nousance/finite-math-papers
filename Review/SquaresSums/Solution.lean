module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Review.SquaresSumsProof.Sums

@[expose] public section

/-! # Different subsets have different sums

Companion to Paper 8, What makes a dense random regular digraph singular?, the first consequence in
Section 5.1. X is uniform among the binary tables of order n with all line sums d = pn,
η ≤ p ≤ 1 - η, H is the binary entropy with the natural logarithm and α log 3 < H(η). An event is
negligible if its probability is at most exp(-nH - cn) for some c > 0 and all large n. -/

noncomputable section
namespace FiniteMath.Verification.SquaresSums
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
def bi (b : Bool) : ℤ := if b then 1 else 0

/-- The integer vector a has a constant image under the transpose of X, and only the divisors of
one divide all its differences. -/
def Rel {n : ℕ} (X : Fin n → Fin n → Bool) (a : Fin n → ℤ) : Prop :=
  (∃ c : ℤ, ∀ k, ∑ l, a l * bi (X l k) = c) ∧ ∀ m : ℤ, (∀ l l', m ∣ a l - a l') → m ∣ 1

/-- Distinct equal-sized subsets of the first k entries of a have different sums. -/
def DistinctSums {n : ℕ} (k : ℕ) (a : Fin n → ℤ) : Prop :=
  ∀ S S' : Finset (Fin n), (∀ i ∈ S, (i : ℕ) < k) → (∀ i ∈ S', (i : ℕ) < k) → #S = #S' → S ≠ S' →
    ∑ i ∈ S, a i ≠ ∑ i ∈ S', a i

/-- It is negligible that the event E holds and the vector a does not have distinct sums on its first
⌊αn⌋ entries. -/
theorem distinct_sums {η α : ℝ} (hη : 0 < η) (hα : 0 < α) (hα1 : α * Real.log 3 < Real.binEntropy η) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ d : ℕ, (d : ℝ) = p * n →
      pr n n d d (fun X => Core p X ∧ ∃ a, Rel X a ∧ ¬ DistinctSums ⌊α * n⌋₊ a) ≤
        Real.exp (-(n * Real.binEntropy p) - c * n) := by
  by_cases hη1 : η ≤ 1 / 2
  swap
  · exact ⟨1, one_pos, 0, fun n _ p p1 p2 => absurd (p1.trans p2) (by linarith)⟩
  obtain ⟨c, c0, n₀, H⟩ := SquaresCt.sums_rare hη hη1 hα hα1
  refine ⟨c, c0, n₀, fun n hn p p1 p2 d hd => le_trans (MarginPairs.pr_mono fun X _ hX => ⟨hX.1, ?_⟩) (H n hn p p1 p2 d hd)⟩
  obtain ⟨a, ha, h⟩ := hX.2
  unfold DistinctSums at h
  push Not at h
  obtain ⟨S, S', h1, h2, h3, h4, h5⟩ := h
  exact ⟨a, ha, S, S', h1, h2, h3, h4, h5⟩

end FiniteMath.Verification.SquaresSums
