module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-! # Counting maximal sign sections by their support

A space of allowed columns is maximal at codimension `k` when it contains `2^(m-k)` sign vectors.
Two labels share a block when their coordinates are equal or opposite on the whole space. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkMatching

open Finset Module
open scoped Classical

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

def Maximal (k : ℕ) (V : Space m) : Prop :=
  finrank ℝ V + k = m ∧ (univ.filter fun y : Fin m → Bool => signs y ∈ V).card = 2^(m-k)

def Same (V : Space m) (i j : Fin m) : Prop := (∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j)

/-- A label is active when its coordinate vector lies outside `V`. -/
def support (V : Space m) : ℕ := (univ.filter fun i => Pi.single i (1:ℝ) ∉ V).card

/-- A signed matching: the nonsingleton blocks are `k` disjoint pairs. -/
def Matching (k : ℕ) (V : Space m) : Prop :=
  Maximal k V ∧
    ∃ e : Fin k × Bool ↪ Fin m, ∀ i j, i ≠ j → (Same V i j ↔ ∃ a b, i = e (a, b) ∧ j = e (a, !b))

/-- The nonsingleton blocks are one triple and `k-2` pairs, all disjoint. -/
def TripleAndPairs (k : ℕ) (V : Space m) : Prop :=
  Maximal k V ∧
    ∃ (t : Fin 3 ↪ Fin m) (e : Fin (k-2) × Bool ↪ Fin m), (∀ u z, t u ≠ e z) ∧
      ∀ i j, i ≠ j → (Same V i j ↔
        ((∃ u, i = t u) ∧ ∃ u, j = t u) ∨ ∃ a b, i = e (a, b) ∧ j = e (a, !b))

/-- The number `(m)_(2k) / k!` of signed matchings. -/
theorem matching_count (m k : ℕ) :
    {V : Space m | Matching k V}.ncard * k.factorial = m.descFactorial (2*k) := by
  sorry

/-- At most `2k` labels are active. The value `2k` means a matching, and for `k ≥ 2` the value
`2k-1` means one triple and `k-2` pairs. -/
theorem shapes (m k : ℕ) (V : Space m) (hV : Maximal k V) :
    support V ≤ 2*k ∧ (support V = 2*k ↔ Matching k V) ∧
      (2 ≤ k → (support V = 2*k-1 ↔ TripleAndPairs k V)) := by
  sorry

/-- The signed count of one triple and `k-2` pairs, in both forms of the paper, and when it is
positive. -/
theorem triple_count (m k : ℕ) (hk : 2 ≤ k) :
    {V : Space m | TripleAndPairs k V}.ncard * (k-2).factorial =
      4 * m.choose 3 * (m-3).descFactorial (2*k-4) ∧
    {V : Space m | TripleAndPairs k V}.ncard * (3 * (k-2).factorial) =
      2 * m.descFactorial (2*k-1) ∧
    (0 < {V : Space m | TripleAndPairs k V}.ncard ↔ 2*k-1 ≤ m) := by
  sorry

/-- All further shapes together have only `O_k(m^(2k-2))` members. -/
theorem further_shapes (k : ℕ) :
    ∃ C : ℕ, ∀ m, 1 ≤ m →
      {V : Space m | Maximal k V ∧ ¬ Matching k V ∧ ¬ TripleAndPairs k V}.ncard ≤ C * m^(2*k-2) := by
  sorry

/-- At codimension two each maximal space is a signed triple or a signed matching and never both.
The exact fraction of triples on the list is `4/(3m-5)`. -/
theorem deficiency_two (m : ℕ) :
    {V : Space m | TripleAndPairs 2 V}.ncard = 4 * m.choose 3 ∧
    {V : Space m | Matching 2 V}.ncard = 12 * m.choose 4 ∧
    (∀ V : Space m, Maximal 2 V → (TripleAndPairs 2 V ↔ ¬ Matching 2 V)) ∧
    (3 ≤ m → ({V : Space m | TripleAndPairs 2 V}.ncard : ℝ) / {V : Space m | Maximal 2 V}.ncard =
      4 / (3*m - 5)) := by
  sorry

/-- The rows of the table of counts per side. -/
theorem side_table :
    [3, 4, 5, 10, 20].map (fun m => ({V : Space m | TripleAndPairs 2 V}.ncard,
      {V : Space m | Matching 2 V}.ncard)) =
      [(4, 0), (16, 12), (40, 60), (480, 2520), (4560, 58140)] := by
  sorry

/-- The number `2^k S(m,m-k)` is a polynomial in `m`. Its second coefficient is the leading
coefficient `2/(3(k-2)!)` of the count with one triple, less the contribution `k(2k-1)/k!` from
expanding `(m)_(2k)/k!`. -/
theorem second_coefficient (k : ℕ) (hk : 2 ≤ k) :
    ∃ p : Polynomial ℚ, (∀ m : ℕ, k ≤ m → p.eval (m:ℚ) = 2^k * Nat.stirlingSecond m (m-k)) ∧
      p.natDegree = 2*k ∧ p.coeff (2*k) = 1 / k.factorial ∧
      p.coeff (2*k-1) = 2 / (3 * (k-2).factorial) - k * (2*k-1) / k.factorial := by
  sorry

end FiniteMath.Verification.ExpansionLinkMatching
end
