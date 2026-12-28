module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic
public import Review.LawExtraProof.PairsLimit

@[expose] public section

/-! Paper 2, the proposition of the section "What disjoint pairs rule out", for fair bits. The rank is taken
over the complex numbers. The proof file does not import the statement file. The statements were prepared by the
same project as the proofs. -/

noncomputable section
namespace FiniteMath.Verification.LawPairs
open Finset Filter Matrix
open scoped Classical Topology Nat

variable {n : ℕ}

/-- The numbers zero and one. -/
def bit (b : Bool) : ℂ := if b then 1 else 0

/-- The probability of an event for an `n` by `n` matrix of independent fair bits: the proportion of the
`2^(n²)` arrays for which it occurs. -/
def prob (E : Matrix (Fin n) (Fin n) ℂ → Prop) : ℝ :=
  (#{X : Matrix (Fin n) (Fin n) Bool | E (X.map bit)} : ℝ) / 2 ^ (n * n)

/-- The matrix has rank at most `n-k`. -/
def corank (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop := M.rank + k ≤ n

/-- For some `t` from zero to `k`, there are `t` zero rows and `k-t+1` further rows that are pairwise equal
up to sign. -/
def zeroOrEqualRows (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ t ≤ k, ∃ Z S : Finset (Fin n), Disjoint Z S ∧ #Z = t ∧ #S = k - t + 1 ∧
    (∀ i ∈ Z, ∀ j, M i j = 0) ∧
    ∀ i ∈ S, ∀ i' ∈ S, (∀ j, M i j = M i' j) ∨ ∀ j, M i j = -M i' j

/-- The row or column events proposed by Jain, Sah and Sawhney after Conjecture 1.2 in arXiv v1. -/
def proposed (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  zeroOrEqualRows k M ∨ zeroOrEqualRows k Mᵀ

/-- There are `2k` different rows that form `k` pairs of equal rows. -/
def equalPairs (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ e : Fin k × Bool ↪ Fin n, ∀ i j, M (e (i, false)) j = M (e (i, true)) j

/-- Each proposed event, and each set of `k` disjoint equal pairs, loses at least `k` dimensions. -/
theorem corank_of_event (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (proposed k M → corank k M) ∧ (equalPairs k M → corank k M) := by
  exact FiniteMath.LawPairs.corank_of_event k M

/-- The probability of `k` disjoint pairs of equal rows, for each fixed `k`, including zero. -/
theorem equal_pairs_probability (k : ℕ) :
    Tendsto (fun n : ℕ => prob (n := n) (equalPairs k) /
      ((n.descFactorial (2 * k) : ℝ) / (2 ^ k * k !) * (1 / 2) ^ (k * n))) atTop (𝓝 1) := by
  exact FiniteMath.LawPairs.equal_pairs_probability k

/-- The proposed events account for only `O(n^(1-k))` of the probability of corank at least `k`. -/
theorem proposed_share (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, 0 < prob (n := n) (corank k) ∧
      prob (n := n) (proposed k) / prob (n := n) (corank k) ≤ C * (n : ℝ) ^ (1 - k : ℤ) := by
  exact FiniteMath.LawPairs.proposed_share k hk

/-- The two probabilities do not agree up to a factor `1 + o(1)`: their quotient tends to zero. -/
theorem suggestion_fails (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => prob (n := n) (proposed k) / prob (n := n) (corank k)) atTop (𝓝 0) := by
  exact FiniteMath.LawPairs.suggestion_fails k hk

end FiniteMath.Verification.LawPairs
