module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Corank caused by a single block

Proposition 4a of the companion on relations behind a deficiency. The matrices are n by n
with independent fair bits. A true entry denotes one.
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionSingleBlock

open Filter Finset Asymptotics
open scoped Classical

variable {n : ℕ}

/-- The probability of an event under fair bits. -/
def probability (n : ℕ) (E : (Fin n → Fin n → Bool) → Prop) : ℝ :=
  ((univ.filter E).card : ℝ) / 2^(n*n)

/-- For some t ≤ k there are t zero rows and k−t+1 further equal rows. -/
def RowBlock (k : ℕ) (x : Fin n → Fin n → Bool) : Prop :=
  ∃ t ≤ k, ∃ Z J : Finset (Fin n), Disjoint Z J ∧ Z.card = t ∧ J.card = k - t + 1 ∧
    (∀ i ∈ Z, ∀ j, x i j = false) ∧ ∀ i ∈ J, ∀ i' ∈ J, x i = x i'

/-- The event B_k: a block among the rows or among the columns. -/
def Block (k : ℕ) (x : Fin n → Fin n → Bool) : Prop := RowBlock k x ∨ RowBlock k fun i j => x j i

/-- The number H_k(n) of patterns on one side. -/
def patterns (k n : ℕ) : ℕ := n.choose k + n.choose (k+1) * (2^(k+1) - k - 2)

/-- The event D ≥ k: the real corank of the bit matrix is at least k. -/
def Corank (k : ℕ) (x : Fin n → Fin n → Bool) : Prop :=
  (Matrix.of fun i j => if x i j then (1:ℝ) else 0 : Matrix (Fin n) (Fin n) ℝ).rank + k ≤ n

/-- The share of B_k among the matrices of corank at least k. -/
def share (k n : ℕ) : ℝ := probability n (Block k) / probability n (Corank k)

theorem block_probability (k : ℕ) (hk : 2 ≤ k) :
    (fun n => probability n (Block k)) ~[atTop]
      fun n => 2 * (patterns k n : ℝ) * (1/2)^(k*n) := by
  sorry

theorem share_count (k : ℕ) (hk : 2 ≤ k) :
    share k ~[atTop] fun n => (patterns k n : ℝ) / Nat.stirlingSecond (n+1) (n+1-k) := by
  sorry

theorem count_power (k : ℕ) (hk : 2 ≤ k) :
    (fun n : ℕ => (patterns k n : ℝ) / Nat.stirlingSecond (n+1) (n+1-k)) ~[atTop]
      fun n => 2^k * (2^(k+1) - k - 2) / (k+1) * (n:ℝ)^(1 - (k:ℤ)) := by
  sorry

theorem share_power (k : ℕ) (hk : 2 ≤ k) :
    share k ~[atTop] fun n => 2^k * (2^(k+1) - k - 2) / (k+1) * (n:ℝ)^(1 - (k:ℤ)) := by
  sorry

theorem share_two : share 2 ~[atTop] fun n => 16 / (3 * (n:ℝ)) := by
  sorry

/-- The exact difference of the two counts at k = 2. -/
theorem count_two (n : ℕ) (hn : 1 ≤ n) :
    Nat.stirlingSecond (n+1) (n-1) = patterns 2 n + 3 * n.choose 4 := by
  sorry

end FiniteMath.Verification.ExpansionSingleBlock
end
