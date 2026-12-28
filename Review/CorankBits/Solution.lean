module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.CorankExtraProof.BitRates

@[expose] public section

/-! # Rank loss for matrices of independent fair bits

Each entry is 0 or 1 with probability one half. Rank is ordinary real rank. The deficiency `k`
is counted from the number `m` of rows, and `m ≤ n`. The base two logarithm of the probability of
deficiency `k` is asymptotic to `-nk`, with one cutoff on `n` for all `1 ≤ k ≤ m ≤ n`. -/

noncomputable section
namespace FiniteMath.Verification.CorankBits

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def bits (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 0 ∨ A i j = 1}

def signs (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 1 ∨ A i j = -1}

variable {m n : ℕ}

/-- The probability of `E` for a uniformly chosen member of the finite set `S`. For `bits` and
`signs` this is the law of independent fair entries. -/
def prob (S : Set (Mat m n)) (E : Mat m n → Prop) : ℝ := ({A ∈ S | E A}.ncard : ℝ) / S.ncard

/-- Rank `m - k`, written without subtraction. -/
def exactProb (S : Set (Mat m n)) (k : ℕ) : ℝ := prob S fun A => A.rank + k = m

/-- Rank at most `m - k`, written without subtraction. -/
def tailProb (S : Set (Mat m n)) (k : ℕ) : ℝ := prob S fun A => A.rank + k ≤ m

/-- The relative error of `nk` as an estimate of `-log₂ p`. -/
def error (n k : ℕ) (p : ℝ) : ℝ := |(-Real.logb 2 p) / ((n : ℝ) * k) - 1|

/-- The number of matrices of each kind, so that no denominator vanishes. -/
theorem sizes (m n : ℕ) : (bits m n).ncard = 2 ^ (m*n) ∧ (signs m n).ncard = 2 ^ (m*n) := by
  exact ⟨CorankExtra.bits_card m n, CorankExtra.signs_card m n⟩

#print axioms sizes

/-- The border construction for one sign matrix. Its interior, corrected by the signs of the
first row and column, is a bit matrix of rank one less. -/
theorem border_rank {A : Mat (n+1) (n+1)} (hA : A ∈ signs (n+1) (n+1)) :
    let B : Mat n n := Matrix.of fun i j =>
      (1 - A 0 0 * A 0 j.succ * A i.succ 0 * A i.succ j.succ) / 2
    B ∈ bits n n ∧ A.rank = B.rank + 1 := by
  exact CorankExtra.border_rank hA

#print axioms border_rank

/-- The exact counts for each rank. The factor is the number of choices for the first row and
column. -/
theorem border_count (n r : ℕ) :
    {A ∈ signs (n+1) (n+1) | A.rank = r + 1}.ncard =
      2 ^ (2*n+1) * {B ∈ bits n n | B.rank = r}.ncard := by
  have h := CorankExtra.border_count n fun s => s = r + 1
  simp only [Nat.add_right_cancel_iff] at h
  exact h

#print axioms border_count

/-- Signs of order `n + 1` and bits of order `n` have the same law of the deficiency. -/
theorem border (n k : ℕ) :
    exactProb (signs (n+1) (n+1)) k = exactProb (bits n n) k ∧
    tailProb (signs (n+1) (n+1)) k = tailProb (bits n n) k := by
  exact CorankExtra.border n k

#print axioms border

/-- The rate for square matrices, uniform for `1 ≤ k ≤ n`. -/
theorem uniform_square (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 1 ≤ k → k ≤ n →
      let p := tailProb (bits n n) k
      (2 : ℝ) ^ (-(n : ℝ)*k) ≤ p ∧ p ≤ (2 : ℝ) ^ (-(1-ε)*n*k) ∧ error n k p ≤ ε := by
  exact CorankExtra.bits_uniform ε hε

#print axioms uniform_square

/-- The rate for `m ≤ n`, for rank exactly `m - k` and at most `m - k`, uniform in `m` and `k`. -/
theorem rectangular_exact_and_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m n k : ℕ, N ≤ n → 1 ≤ k → k ≤ m → m ≤ n →
      let q := exactProb (bits m n) k
      let p := tailProb (bits m n) k
      (2 : ℝ) ^ (-(n : ℝ)*k) ≤ q ∧ q ≤ p ∧ p ≤ (2 : ℝ) ^ (-(1-ε)*n*k) ∧
      error n k q ≤ ε ∧ error n k p ≤ ε := by
  exact CorankExtra.bits_rectangle ε hε

#print axioms rectangular_exact_and_tail

/-- The upper bound with the error in the base, as Song and Wang state it. They treat biased
bits as well, and `k` at most a small multiple of `√(log n)`. -/
theorem base_form (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 1 ≤ k → k ≤ n → tailProb (bits n n) k ≤ (1/2 + ε) ^ (k*n) := by
  exact CorankExtra.bits_base ε hε

#print axioms base_form

end FiniteMath.Verification.CorankBits
