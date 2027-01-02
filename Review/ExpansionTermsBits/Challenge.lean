module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! # Three terms for matrices of fair bits

An `n × n` matrix has independent entries 0 and 1, each with probability one half, and real rank.
Its corank has the expansion of a sign matrix with `n + 1` in place of `n`. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsBits

open Finset
open scoped Classical

/-- The matrix of an array. False stands for 0 when `bits` is true, and for -1 otherwise. -/
def matrix (bits : Bool) {n : ℕ} (x : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if x i j then 1 else if bits then 0 else -1

/-- The probability of corank at least `k`. -/
def tail (bits : Bool) (n k : ℕ) : ℝ :=
  ((univ : Finset (Fin n → Fin n → Bool)).filter fun x => (matrix bits x).rank + k ≤ n).card /
    2 ^ (n * n)

/-- The probability of corank exactly `k`. -/
def point (bits : Bool) (n k : ℕ) : ℝ :=
  ((univ : Finset (Fin n → Fin n → Bool)).filter fun x => (matrix bits x).rank + k = n).card /
    2 ^ (n * n)

/-- `N_j(n) = S(n, n - j)`, and zero for `j > n`. -/
def N (j n : ℕ) : ℕ := if j ≤ n then Nat.stirlingSecond n (n - j) else 0

/-- The polynomials `F_k`, `G_k` and `H_k`. For `j > n` the binomials are multiplied by zero. -/
def F (k n : ℕ) : ℕ := 2 ^ (k + 1) * N k n
def G (k n : ℕ) : ℕ := 2 ^ (k + 3) * N (k - 1) n * (n - (k - 1)).choose 4
def H (k n : ℕ) : ℕ :=
  2 ^ (k + 5) * N (k - 1) n * (n - (k - 1)).choose 6 +
    15 * 2 ^ (k + 4) * N (k - 2) n * (n - (k - 2)).choose 6

/-- The three terms, with `a = 2^(-k)`. -/
def terms (k n : ℕ) : ℝ :=
  let a : ℝ := (1/2) ^ k
  F k n * a ^ n + G k n * (3/4 * a) ^ n + H k n * (5/8 * a) ^ n

/-- The three terms at `k = 2`, written with binomials. -/
def termsTwo (n : ℕ) : ℝ :=
  (24 * n.choose 4 + 8 * n.choose 3) * (1/4) ^ n +
    (480 * n.choose 6 + 320 * n.choose 5) * (3/16) ^ n +
    (3584 * n.choose 8 + 2688 * n.choose 7 + 960 * n.choose 6) * (5/32) ^ n

/-- The first row and column can be normalized: a bit matrix has the corank law of a sign matrix
with one more row and column. -/
theorem border (n k : ℕ) :
    tail true n k = tail false (n + 1) k ∧ point true n k = point false (n + 1) k := by
  sorry

/-- Theorem 1 for fair bits: corank at least `k`. -/
theorem three_terms (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |tail true n k - terms k (n + 1)| ≤ C * (121/200 * (1/2) ^ k) ^ (n + 1) := by
  sorry

/-- Theorem 1 for fair bits: corank exactly `k`. -/
theorem three_terms_exact (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |point true n k - terms k (n + 1)| ≤ C * (121/200 * (1/2) ^ k) ^ (n + 1) := by
  sorry

/-- Both probabilities for fair bits at `k = 2`, with the smaller error. -/
theorem corank_two :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |tail true n 2 - termsTwo (n + 1)| ≤ C * (29/200) ^ (n + 1) ∧
      |point true n 2 - termsTwo (n + 1)| ≤ C * (29/200) ^ (n + 1) := by
  sorry

/-- The two ways to write the three terms at `k = 2` agree in every dimension. -/
theorem terms_two (n : ℕ) : terms 2 n = termsTwo n := by
  sorry

end FiniteMath.Verification.ExpansionTermsBits
end
