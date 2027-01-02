module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Review.Expansion.Solution
public import Review.ExpansionProof.LinkFixed
public import Review.ExpansionSuppProof.Coefficients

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

theorem tail_old (n k : ℕ) : tail false n k = FiniteMath.Review.Expansion.tail n k := rfl
theorem point_old (n k : ℕ) : point false n k = FiniteMath.Review.Expansion.point n k := rfl

theorem terms_old (k n : ℕ) : terms k n = FiniteMath.Review.Expansion.expansion n k := by
  rw [terms, FiniteMath.Review.Expansion.expansion, F, G, H, pow_mul]
  push_cast
  rfl

/-- The first row and column can be normalized: a bit matrix has the corank law of a sign matrix
with one more row and column. -/
theorem border (n k : ℕ) :
    tail true n k = tail false (n + 1) k ∧ point true n k = point false (n + 1) k := by
  have h (p : Bool) := FiniteMath.Boundary.Links.border_rankMass p n n k
  exact ⟨by simpa [tail, matrix, FiniteMath.Boundary.Links.rankMass, FiniteMath.Boundary.Links.array] using h false,
    by simpa [point, matrix, FiniteMath.Boundary.Links.rankMass, FiniteMath.Boundary.Links.array] using h true⟩

#print axioms border

/-- Theorem 1 for fair bits: corank at least `k`. -/
theorem three_terms (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |tail true n k - terms k (n + 1)| ≤ C * (121/200 * (1/2) ^ k) ^ (n + 1) := by
  obtain ⟨C, hC, h⟩ := FiniteMath.Review.Expansion.three_terms k hk
  exact ⟨C, hC, fun n => by rw [(border n k).1, tail_old, terms_old]; exact h (n + 1)⟩

#print axioms three_terms

/-- Theorem 1 for fair bits: corank exactly `k`. -/
theorem three_terms_exact (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |point true n k - terms k (n + 1)| ≤ C * (121/200 * (1/2) ^ k) ^ (n + 1) := by
  obtain ⟨C, hC, h⟩ := FiniteMath.Review.Expansion.three_terms_exact k hk
  exact ⟨C, hC, fun n => by rw [(border n k).2, point_old, terms_old]; exact h (n + 1)⟩

#print axioms three_terms_exact

/-- Both probabilities for fair bits at `k = 2`, with the smaller error. -/
theorem corank_two :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |tail true n 2 - termsTwo (n + 1)| ≤ C * (29/200) ^ (n + 1) ∧
      |point true n 2 - termsTwo (n + 1)| ≤ C * (29/200) ^ (n + 1) := by
  obtain ⟨C, hC, h⟩ := FiniteMath.Review.Expansion.corank_two
  obtain ⟨D, _, h'⟩ := FiniteMath.Review.Expansion.corank_two_exact
  refine ⟨max C D, lt_max_of_lt_left hC, fun n => ?_⟩
  have hp : (0 : ℝ) ≤ (29/200) ^ (n + 1) := by positivity
  rw [(border n 2).1, (border n 2).2, tail_old, point_old]
  exact ⟨(h (n + 1)).trans (mul_le_mul_of_nonneg_right (le_max_left C D) hp),
    (h' (n + 1)).trans (mul_le_mul_of_nonneg_right (le_max_right C D) hp)⟩

#print axioms corank_two

/-- The two ways to write the three terms at `k = 2` agree in every dimension. -/
theorem terms_two (n : ℕ) : terms 2 n = termsTwo n := by
  have hF : F 2 n = 24 * n.choose 4 + 8 * n.choose 3 := by
    rcases n with _ | _ | n
    · rfl
    · rfl
    · rw [F, N, ite_eq_left (by omega : 2 ≤ n + 1 + 1), show n + 1 + 1 - 2 = n by omega,
        FiniteMath.Boundary.Expansion.Supp.stirling_two]
      ring
  have hN (s : ℕ) : N 1 n * (n - 1).choose s =
      (s + 2).choose 2 * n.choose (s + 2) + (s + 1).choose 2 * n.choose (s + 1) := by
    rcases n with _ | n
    · simp [N]
    · rw [N, ite_eq_left (by omega : 1 ≤ n + 1), Nat.add_sub_cancel,
        Nat.stirlingSecond_succ_self_left, FiniteMath.Boundary.Expansion.Supp.choose_pair]
  have hG : G 2 n = 480 * n.choose 6 + 320 * n.choose 5 := by
    have h := hN 4
    simp only [show (4 + 2).choose 2 = 15 by decide, show (4 + 1).choose 2 = 10 by decide] at h
    change 32 * N 1 n * (n - 1).choose 4 = _
    rw [mul_assoc, h]
    ring
  have hH : H 2 n = 3584 * n.choose 8 + 2688 * n.choose 7 + 960 * n.choose 6 := by
    have h := hN 6
    simp only [show (6 + 2).choose 2 = 28 by decide, show (6 + 1).choose 2 = 21 by decide] at h
    change 128 * N 1 n * (n - 1).choose 6 + 960 * N 0 n * n.choose 6 = _
    rw [mul_assoc, h, N, ite_eq_left (Nat.zero_le n), Nat.sub_zero, Nat.stirlingSecond_self]
    ring
  rw [terms, termsTwo, hF, hG, hH]
  push_cast
  norm_num

#print axioms terms_two

end FiniteMath.Verification.ExpansionTermsBits
end
