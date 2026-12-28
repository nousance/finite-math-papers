module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
public import Mathlib.Topology.Defs.Basic
public import Review.CliqueTopologyProof.RangesLaw

@[expose] public section

/-! # Explicit ranges for the numbers of open sets of finite topologies

From 515 points on, every integer in a long interval is the number of antichains of an order on
`n` points. The numbers of antichains of these orders are the numbers of open sets of the T₀
topologies on `n` points, which is the first theorem of `CliqueTopologies`. -/

noncomputable section
namespace FiniteMath.Verification.CliqueOrderRanges

open scoped Topology

/-- The number of open sets of a topology on `n` points. -/
def openCount {n : ℕ} (t : TopologicalSpace (Fin n)) : ℕ := {U : Set (Fin n) | IsOpen[t] U}.ncard

/-- The numbers of open sets of all topologies on `n` points. -/
def T (n : ℕ) : Set ℕ := {k | ∃ t : TopologicalSpace (Fin n), openCount t = k}

/-- The number of antichains of an order on `n` points, counting the empty one. An antichain is a
set of points no two of which are comparable. Orders are written as `≤`, so distinct points are
meant. -/
def antichainCount {n : ℕ} (P : PartialOrder (Fin n)) : ℕ :=
  {S : Set (Fin n) | IsAntichain P.le S}.ncard

/-- The least integer `k ≥ 2` that is not the number of open sets of a topology on `n` points. -/
def firstMissing (n : ℕ) : ℕ := sInf {k | 2 ≤ k ∧ k ∉ T n}

/-- The number `r(n)`, for `n ≥ 515`. -/
def rate (n : ℕ) : ℚ :=
  if n < 736 then 3/4 else if n < 1699 then 4/5 else if n < 3900 then 9/10 else 19/20

/-- The theorem on explicit ranges. Every integer `y > n` whose binary logarithm, rounded down, is
at most `r(n)·n` is the number of antichains of an order on `n` points, and the first missing number
of open sets is larger than `2^(r(n)·n)`. -/
theorem explicit_ranges {n : ℕ} (hn : 515 ≤ n) :
    (∀ y, n < y → (Nat.log 2 y : ℚ) ≤ rate n * n →
      ∃ P : PartialOrder (Fin n), antichainCount P = y) ∧
    (2:ℝ)^((rate n * n : ℚ) : ℝ) < firstMissing n := by
  exact CliqueTopology.explicit_ranges hn

#print axioms explicit_ranges

/-- The table after the theorem. For each pair `(n, E₀)` every integer `y` with `n < y < 2^E₀` is
the number of antichains of an order on `n` points. The pairs were found by a search, and other
constructions may reach further. In particular the entry for 512 ends at the first exponent that
the search does not reach. -/
theorem table : ∀ p ∈ [(512, 381), (1024, 875), (1153, 992), (2048, 1877), (4096, 3908),
      (8192, 7988), (16384, 16152), (65536, 65278)],
    ∀ y, p.1 < y → y < 2^p.2 → ∃ P : PartialOrder (Fin p.1), antichainCount P = y := by
  exact CliqueTopology.table

#print axioms table

end FiniteMath.Verification.CliqueOrderRanges
