module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Review.CorankFastProof.Final

@[expose] public section

/-! # A faster rate of rank loss

The entries of an `m × n` matrix, `m ≤ n`, are independent and fair, either signs or bits. Its
rank is `m - k`, or at most `m - k`, with probability `2^(-(1-δ)nk)`, where `0 ≤ δ ≤ 7/u` under
either of two conditions on `n`, `k` and `u`. Hence `δ` is of order `1 / √(log₂ n)` uniformly in
`k`, and also of order `k/n + √(log₂ n / n)`. -/

noncomputable section
namespace FiniteMath.Verification.CorankFast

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

/-- The number `δ` with `p = 2^(-(1-δ)nk)`, for positive `p`. -/
def loss (n k : ℕ) (p : ℝ) : ℝ := 1 + Real.logb 2 p / ((n : ℝ) * k)

/-- The probability is positive, at least `2^(-nk)`, and at most `2^(-(1-δ)nk)`. -/
def Within (n k : ℕ) (δ p : ℝ) : Prop := 0 < p ∧ 0 ≤ loss n k p ∧ loss n k p ≤ δ

/-- The bound for all four probabilities. Signs cannot have rank zero, so there `k < m`. -/
def AllWithin (m n k : ℕ) (δ : ℝ) : Prop :=
  (k < m → Within n k δ (exactProb (signs m n) k) ∧ Within n k δ (tailProb (signs m n) k)) ∧
    Within n k δ (exactProb (bits m n) k) ∧ Within n k δ (tailProb (bits m n) k)

/-- Either `n` is enormous compared with `u`, for every `k`, or `k/n` is small compared with
`1/u` and `n` need only be polynomial in `u`. Here `Nat.clog 2 u` is `log₂ u` rounded up. -/
def Ready (n k u : ℕ) : Prop :=
  2^61 * (u : ℝ)^2 ≤ Real.logb 2 n ∨
    (2^66 * u^2 * Nat.clog 2 u ≤ n ∧ (k : ℝ) ≤ n / (2^56 * u))

/-- The relative loss in the exponent is at most `7/u`. -/
theorem faster {u : ℕ} (hu : 16 ≤ u) {m n k : ℕ} (hn : Ready n k u)
    (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) : AllWithin m n k (7 / u) := by
  exact CorankFast.all_ready hu hn hk hkm hmn

#print axioms faster

/-- The error is `O(1 / √(log₂ n))`, with one constant for all `m` and `k`. -/
theorem uniform_order : ∃ C : ℝ, ∀ m n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ m → m ≤ n →
    AllWithin m n k (C / √(Real.logb 2 n)) := by
  exact ⟨2^35, fun _ _ _ h2 hk hkm hmn => CorankFast.order_uniform h2 hk hkm hmn⟩

#print axioms uniform_order

/-- The error is `O(k/n + √(log₂ n / n))`, again with one constant for all `m` and `k`. -/
theorem small_order : ∃ C : ℝ, ∀ m n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ m → m ≤ n →
    AllWithin m n k (C * ((k : ℝ) / n + √(Real.logb 2 n / n))) := by
  exact ⟨2^60, fun _ _ _ h2 hk hkm hmn => CorankFast.order_small h2 hk hkm hmn⟩

#print axioms small_order

end FiniteMath.Verification.CorankFast
