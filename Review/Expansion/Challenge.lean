module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# Three terms of the fixed-corank expansion for random sign matrices

The event is counted over all binary arrays. Each array represents one
real sign matrix. Every array has probability 2^(-n²). All cutoff and
error constants may depend on the fixed corank.
-/

noncomputable section
namespace FiniteMath.Review.Expansion

open Filter Topology
open scoped Classical

def signs {n : ℕ} (W : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if W i j then 1 else -1

def tail (n k : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter
    (fun W => (signs W).rank + k ≤ n)).card : ℝ) / (2 : ℝ) ^ (n * n)

def point (n k : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter
    (fun W => (signs W).rank + k = n)).card : ℝ) / (2 : ℝ) ^ (n * n)

/-- Partitions of n labels into n−d blocks, zero if d > n. -/
def partitions (n d : ℕ) : ℕ :=
  if d ≤ n then Nat.stirlingSecond n (n - d) else 0

def expansion (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + 1) * partitions n k * (1 / 2 : ℝ) ^ (k * n) +
  (2 : ℝ) ^ (k + 3) * partitions n (k - 1) *
    (n - (k - 1)).choose 4 * ((3 / 4 : ℝ) * (1 / 2) ^ k) ^ n +
  ((2 : ℝ) ^ (k + 5) * partitions n (k - 1) * (n - (k - 1)).choose 6 +
    15 * (2 : ℝ) ^ (k + 4) * partitions n (k - 2) * (n - (k - 2)).choose 6) *
      ((5 / 8 : ℝ) * (1 / 2) ^ k) ^ n

def expansionTwo (n : ℕ) : ℝ :=
  (24 * (n.choose 4 : ℝ) + 8 * n.choose 3) * ((1 : ℝ) / 4) ^ n +
    (480 * (n.choose 6 : ℝ) + 320 * n.choose 5) * ((3 : ℝ) / 16) ^ n +
    (3584 * (n.choose 8 : ℝ) + 2688 * n.choose 7 + 960 * n.choose 6) *
      ((5 : ℝ) / 32) ^ n

def bitTail (n k : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin n → Fin n → Bool)).filter
    (fun W => (show Matrix (Fin n) (Fin n) ℝ from
      fun i j => if W i j then 1 else 0).rank + k ≤ n)).card : ℝ) / (2 : ℝ) ^ (n * n)

/-- The first three terms for the corank tail, with a strict exponential gap. -/
theorem three_terms (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |tail n k - expansion n k| ≤ C * ((121 / 200 : ℝ) * (1 / 2) ^ k) ^ n := by
  sorry

/-- Exact corank has the same three terms. -/
theorem three_terms_exact (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |point n k - expansion n k| ≤ C * ((121 / 200 : ℝ) * (1 / 2) ^ k) ^ n := by
  sorry

/-- Explicit coefficients at corank two with an improved remainder. -/
theorem corank_two :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |tail n 2 - expansionTwo n| ≤ C * ((29 : ℝ) / 200) ^ n := by
  sorry

/-- The improved error bound also holds at exact corank two. -/
theorem corank_two_exact :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |point n 2 - expansionTwo n| ≤ C * ((29 : ℝ) / 200) ^ n := by
  sorry

/-- In particular, the leading probability is (2/k!) n^(2k) 2^(-kn). -/
theorem leading_constant (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => tail n k /
      ((n : ℝ) ^ (2 * k) * ((1 / 2 : ℝ) ^ k) ^ n))
      atTop (𝓝 (2 / (k.factorial : ℝ))) := by
  sorry

/-- The same leading constant holds for the exact probability. -/
theorem leading_constant_exact (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => point n k /
      ((n : ℝ) ^ (2 * k) * ((1 / 2 : ℝ) ^ k) ^ n))
      atTop (𝓝 (2 / (k.factorial : ℝ))) := by
  sorry

/-- Border reduction transfers all three terms to independent fair bits over ℝ. -/
theorem bit_three_terms (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |bitTail n k - expansion (n + 1) k| ≤
        C * ((121 / 200 : ℝ) * (1 / 2) ^ k) ^ (n + 1) := by
  sorry

end FiniteMath.Review.Expansion
end
