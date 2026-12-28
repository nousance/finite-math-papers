module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Separation.Basic
public import Review.CliqueWindowProof.RangeLaw

@[expose] public section

/-! # Stronger ranges for the numbers of open sets of finite topologies

Two tables of intervals in which every integer is the number of open sets of a T₀ topology on exactly `n`
points. -/

noncomputable section
namespace FiniteMath.Verification.CliqueWindowRanges

open scoped Topology

/-- The number of open sets of a topology on `n` points. -/
def openCount {n : ℕ} (t : TopologicalSpace (Fin n)) : ℕ := {U : Set (Fin n) | IsOpen[t] U}.ncard

/-- The columns `(n₀, r)` of the first table. -/
def columns : List (ℕ × ℚ) := [(10, 2/3), (216, 7/10), (357, 3/4), (468, 4/5), (1253, 9/10),
  (3210, 19/20), (9791, 49/50), (22153, 99/100), (50809, 199/200)]

/-- The columns `(n, E)` of the second table. -/
def individual : List (ℕ × ℕ) := [(512, 412), (1024, 909), (1153, 1036), (2048, 1907), (4096, 3926),
  (8192, 8008), (16384, 16182), (65536, 65292)]

/-- The first part of the theorem. Let `y > n`, and let the binary logarithm of `y`, rounded down, be at
most `r·n` for a column `(n₀, r)` with `n₀ ≤ n`. Then `y` is the number of open sets of a T₀ topology on
exactly `n` points. The first column has `n₀ = 10`, so `n ≥ 10`. -/
theorem window_ranges {n₀ n y : ℕ} {r : ℚ} (column : (n₀, r) ∈ columns) (hn : n₀ ≤ n) (hy : n < y)
    (h : (Nat.log 2 y : ℚ) ≤ r*n) :
    ∃ t : TopologicalSpace (Fin n), @T0Space (Fin n) t ∧ openCount t = y := by
  exact CliqueTopology.Budget.topology_of (CliqueTopology.Budget.rates column hn hy h)

#print axioms window_ranges

/-- The second part of the theorem. For a column `(n, E)` every integer `y` with `n < y < 2^E` is the number
of open sets of a T₀ topology on exactly `n` points. -/
theorem window_table {n E y : ℕ} (column : (n, E) ∈ individual) (hy : n < y) (h : y < 2^E) :
    ∃ t : TopologicalSpace (Fin n), @T0Space (Fin n) t ∧ openCount t = y := by
  exact CliqueTopology.Budget.topology_of (CliqueTopology.Budget.table _ column y hy h)

#print axioms window_table

end FiniteMath.Verification.CliqueWindowRanges
