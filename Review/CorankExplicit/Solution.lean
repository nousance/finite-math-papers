module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.CorankExtraProof.Explicit

@[expose] public section

/-! # An explicit error in the rate of rank loss

The entries of an `m × n` matrix, `m ≤ n`, are independent and fair, either signs or bits. The
probability of deficiency exactly or at least `k` is `2^(-(1-δ)nk)` with `0 ≤ δ ≤ 7/u` as soon as
`log₂ log₂ n ≥ 211 u`, for every integer `u ≥ 16`. Take `1 ≤ k < m` for signs and `1 ≤ k ≤ m` for bits. -/

noncomputable section
namespace FiniteMath.Verification.CorankExplicit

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

/-- The number `δ` with `p = 2^(-(1-δ)nk)`, for `p > 0` and `n*k > 0`. -/
def loss (n k : ℕ) (p : ℝ) : ℝ := 1 + Real.logb 2 p / ((n : ℝ) * k)

/-- For `n*k > 0`, the probability is positive, at least `2^(-nk)`, and at most `2^(-(1-δ)nk)`. -/
def Within (n k : ℕ) (δ p : ℝ) : Prop := 0 < p ∧ 0 ≤ loss n k p ∧ loss n k p ≤ δ

/-- Fair signs. Rank zero is impossible, so `k < m`. -/
theorem explicit_signs {u : ℕ} (hu : 16 ≤ u) {m n k : ℕ}
    (hn : 211 * (u : ℝ) ≤ Real.logb 2 (Real.logb 2 n)) (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) :
    Within n k (7 / u) (exactProb (signs m n) k) ∧ Within n k (7 / u) (tailProb (signs m n) k) := by
  exact CorankExtra.Explicit.explicit_signs hu hn hk hkm hmn

#print axioms explicit_signs

/-- Fair bits, with the zero matrix included at `k = m`. -/
theorem explicit_bits {u : ℕ} (hu : 16 ≤ u) {m n k : ℕ}
    (hn : 211 * (u : ℝ) ≤ Real.logb 2 (Real.logb 2 n)) (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    Within n k (7 / u) (exactProb (bits m n) k) ∧ Within n k (7 / u) (tailProb (bits m n) k) := by
  exact CorankExtra.Explicit.explicit_bits hu hn hk hkm hmn

#print axioms explicit_bits

/-- The relative error is `O(1 / log₂ log₂ n)`, with one constant for all `m` and `k`. -/
theorem order_of_error {m n k : ℕ} (hn : 3376 ≤ Real.logb 2 (Real.logb 2 n))
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    let δ := 1570 / Real.logb 2 (Real.logb 2 n)
    (k < m → Within n k δ (exactProb (signs m n) k) ∧ Within n k δ (tailProb (signs m n) k)) ∧
    Within n k δ (exactProb (bits m n) k) ∧ Within n k δ (tailProb (bits m n) k) := by
  exact CorankExtra.Explicit.order_of_error hn hk hkm hmn

#print axioms order_of_error

end FiniteMath.Verification.CorankExplicit
