module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.CorankLogProof.Final

@[expose] public section

/-! # Uniform logarithmic error in the corank exponent

The entries are independent fair signs or bits. For m ≤ n the relative error in the
exponent nk is bounded by C / log₂ n, for exact rank m-k and the lower tail alike. -/

noncomputable section
namespace FiniteMath.Verification.CorankLog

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

/-- The bound for all four probabilities. Signs cannot have rank zero, so there `k < m`. -/
def AllWithin (m n k : ℕ) (δ : ℝ) : Prop :=
  (k < m → Within n k δ (exactProb (signs m n) k) ∧ Within n k δ (tailProb (signs m n) k)) ∧
    Within n k δ (exactProb (bits m n) k) ∧ Within n k δ (tailProb (bits m n) k)

/-- The reciprocal error parameter w only needs a linear lower bound on log₂ n. -/
theorem linear_cutoff {w : ℕ} (hw : 16 ≤ w) {m n k : ℕ}
    (hn : 2^61 * (w : ℝ) ≤ Real.logb 2 n) (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    AllWithin m n k (7 / w) := by
  exact _root_.CorankLog.all hw hn hk hkm hmn

#print axioms linear_cutoff

/-- The explicit logarithmic estimate for signs and bits in all admissible dimensions. -/
theorem log_rate {m n k : ℕ} (hn : (2 : ℝ)^66 ≤ Real.logb 2 n)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    AllWithin m n k (2^65 / Real.logb 2 n) := by
  exact _root_.CorankLog.log_rate hn hk hkm hmn

#print axioms log_rate

/-- The error is O(1 / log₂ n), with one constant for all m and k. -/
theorem uniform_order : ∃ C : ℝ, ∀ m n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ m → m ≤ n →
    AllWithin m n k (C / Real.logb 2 n) := by
  exact ⟨2^66, fun _ _ _ hn hk hkm hmn => _root_.CorankLog.uniform_order hn hk hkm hmn⟩

#print axioms uniform_order

end FiniteMath.Verification.CorankLog
