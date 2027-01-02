module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Review.SquaresSharpProof.GapRate

@[expose] public section

/-! # Keeping a large coefficient difference

Companion to Paper 8, What makes a dense random regular digraph singular?, the first claim of
Section A.2. X is uniform
among the binary tables of order n with all line sums d = pn, η ≤ p ≤ 1 - η with 0 < η ≤ 1/2, H is
the binary entropy with the natural logarithm and l = log n. An event is negligible if its
probability is at most exp(-nH - cn) for some c > 0 and all large n. -/

noncomputable section
namespace FiniteMath.Verification.SquaresMiddle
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

/-- h = ⌊n / l^2⌋. -/
def h (n : ℕ) : ℕ := ⌊(n : ℝ) / Real.log n ^ 2⌋₊

/-- When σ sorts the entries of a and 2h positions are set aside at each end, the middle range is at
least n^(-5) times the diameter. The positions i, j are the ends of the middle part, and k, l are the
first and the last position. -/
def LargeMiddle {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), Monotone (fun k => a (σ k)) → ∀ i j k l : Fin n,
    (i : ℕ) = 2 * h n → (j : ℕ) + 2 * h n + 1 = n → (k : ℕ) = 0 → (l : ℕ) + 1 = n →
      (a (σ l) : ℝ) - a (σ k) ≤ (n : ℝ) ^ 5 * ((a (σ j) : ℝ) - a (σ i))

/-- Section A.2: outside a negligible event on E the middle range of the sorted entries of a is at
least n^(-5) diam(a). -/
theorem large_middle {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ p, η ≤ p → p ≤ 1 - η → ∀ d : ℕ, (d : ℝ) = p * n →
      pr n n d d (fun X => Core p X ∧ ∃ a, Rel X a ∧ ¬ LargeMiddle a) ≤
        Real.exp (-(n * Real.binEntropy p) - c * n) := by
  obtain ⟨c, c0, n₀, H⟩ := SquaresSh.middle_rare hη hη1
  refine ⟨c, c0, n₀, fun n hn p p1 p2 d hd => le_trans (MarginPairs.pr_mono fun X _ hX => ?_) (H n hn p p1 p2 d hd)⟩
  obtain ⟨core, a, ha, hv⟩ := hX
  unfold LargeMiddle at hv
  push Not at hv
  obtain ⟨σ, m, i, j, k, l, h1, h2, h3, h4, h5⟩ := hv
  exact ⟨core, a, ha, σ, m, i, j, k, l, h1, h2, h3, h4, h5⟩

end FiniteMath.Verification.SquaresMiddle
