module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Which entries are positive?

The counts `C_d(i,j)` of basic zero-one matrices and their refinement `J_d(a,b,q)` by the number
`q` of zero-one vectors in the column span, as in the comparison `ProductTables`. The maximal
pairs of sizes decide which entries are positive and give the largest `q`. -/

noncomputable section
namespace FiniteMath.Verification.ProductSupport

open Finset

/-- A zero-one matrix with distinct nonzero rows and distinct nonzero columns. -/
def Basic {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : Prop :=
  (∀ x y, M x y = 0 ∨ M x y = 1) ∧ Function.Injective M.row ∧ Function.Injective M.col ∧
    (∀ x, M.row x ≠ 0) ∧ ∀ y, M.col y ≠ 0

/-- The number of zero-one vectors in the column span, zero included. -/
def capacity {i j : ℕ} (M : Matrix (Fin i) (Fin j) ℝ) : ℕ :=
  {v : Fin i → ℝ | (∀ x, v x = 0 ∨ v x = 1) ∧ v ∈ Submodule.span ℝ (Set.range M.col)}.ncard

/-- `C_d(i,j)`. -/
def C (d i j : ℕ) : ℕ := {M : Matrix (Fin i) (Fin j) ℝ | Basic M ∧ M.rank = d}.ncard

/-- `J_d(a,b,q)` for `a, b ≥ 1`: the basic matrices with `a - 1` rows, `b - 1` columns,
rank `d` and capacity `q`. -/
def J (d a b q : ℕ) : ℕ :=
  {M : Matrix (Fin (a-1)) (Fin (b-1)) ℝ | Basic M ∧ M.rank = d ∧ capacity M = q}.ncard

/-- The sets `F_d`. The first is `{(1, 1)}`. The next one consists of the maximal pairs among
`(2a, b+1)` and `(a+1, 2b)` with `(a, b)` in the one before. Pairs of numbers are compared in
both entries. -/
def front : ℕ → Set (ℕ × ℕ)
  | 0 => {(1, 1)}
  | m + 1 => {p | Maximal (fun q : ℕ × ℕ =>
      ∃ a b, (a, b) ∈ front m ∧ (q = (2*a, b+1) ∨ q = (a+1, 2*b))) p}

/-- `B(a)`, the largest `q` with a pair `(u,q)` in `F_d` such that `u ≥ a`. -/
def B (d a : ℕ) : ℕ := sSup {q | ∃ u, (u, q) ∈ front d ∧ a ≤ u}

/-- The maximum exists for `a ≤ 2^d`. -/
theorem maximum {d a : ℕ} (h : a ≤ 2^d) :
    IsGreatest {q | ∃ u, (u, q) ∈ front d ∧ a ≤ u} (B d a) := by
  sorry

/-- The positions of the positive entries. -/
theorem positions (d : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < C d (a-1) (b-1) ↔ (d+1 ≤ a ∧ a ≤ 2^d) ∧ d+1 ≤ b ∧ b ≤ B d a := by
  sorry

/-- The largest capacity at each such position. -/
theorem largest_capacity {d a b : ℕ} (ha : d+1 ≤ a) (ha' : a ≤ 2^d) (hb : d+1 ≤ b)
    (hb' : b ≤ B d a) : IsGreatest {q | 0 < J d a b q} (B d a) := by
  sorry

/-- The members `(a i, q i)`, `1 ≤ i ≤ n`, of `F_d` in increasing order of the first entry, with
`a 0 = d`. -/
def Members (d n : ℕ) (a q : ℕ → ℕ) : Prop :=
  a 0 = d ∧ (∀ i < n, a i < a (i+1)) ∧ ∀ p, p ∈ front d ↔ ∃ i < n, p = (a (i+1), q (i+1))

/-- The number of positive entries. The set `F_d` has such an enumeration. -/
theorem number (d : ℕ) : (∃ n a q, Members d n a q) ∧ ∀ n a q, Members d n a q →
    {p : ℕ × ℕ | 0 < C d p.1 p.2}.ncard = ∑ i ∈ range n, (a (i+1) - a i) * (q (i+1) - d) := by
  sorry

/-- The values for `d = 4, …, 12`: the number of positive entries and the number of members
of `F_d`. -/
theorem values : (List.range' 4 9).map
      (fun d => ({p : ℕ × ℕ | 0 < C d p.1 p.2}.ncard, (front d).ncard)) =
    [(46,8), (157,14), (490,22), (1431,34), (3948,52), (10421,72), (26648,104), (66307,140),
      (161919,178)] := by
  sorry

end FiniteMath.Verification.ProductSupport
