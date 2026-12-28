module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Separation.Basic
public import Review.CliqueTopologyProof.OrderLaw

@[expose] public section

/-! # How many open sets can a finite topology have?

The numbers of open sets of the topologies on `n` points, and of those that are T₀. Three
quantities are compared with `n`: the logarithm of how many such numbers there are, the logarithm of
the end of their first run of consecutive integers, and the greatest `b` such that they meet every
residue class modulo `2^b`. The differences from `n` have the same first two terms as for the clique
counts of graphs. All logarithms are to base two. -/

noncomputable section
namespace FiniteMath.Verification.CliqueTopologies

open Finset Filter Real Asymptotics
open scoped Classical Topology

/-! ## Topologies, orders and graphs on `n` points -/

/-- The number of open sets of a topology on `n` points. -/
def openCount {n : ℕ} (t : TopologicalSpace (Fin n)) : ℕ := {U : Set (Fin n) | IsOpen[t] U}.ncard

/-- The numbers of open sets of all topologies on `n` points. -/
def T (n : ℕ) : Set ℕ := {k | ∃ t : TopologicalSpace (Fin n), openCount t = k}

/-- The numbers of open sets of the T₀ topologies on `n` points. -/
def T₀ (n : ℕ) : Set ℕ := {k | ∃ t : TopologicalSpace (Fin n), @T0Space (Fin n) t ∧ openCount t = k}

/-- The number of antichains of an order on `n` points, counting the empty one. An antichain is a
set of points no two of which are comparable. Orders are written as `≤`, so distinct points are
meant. -/
def antichainCount {n : ℕ} (P : PartialOrder (Fin n)) : ℕ :=
  {S : Set (Fin n) | IsAntichain P.le S}.ncard

/-- The number of cliques of a graph, counting the empty clique. -/
def cliqueCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  #(univ.filter fun S : Finset V => G.IsClique (S : Set V))

/-- All clique counts of graphs on n vertices. -/
def spectrum (n : ℕ) : Finset ℕ := univ.image fun G : SimpleGraph (Fin n) => cliqueCount G

/-- The numbers of open sets of the T₀ topologies are the numbers of antichains of the orders. All
topologies on `n` points give the numbers of the T₀ topologies on `1, …, n` points. The numbers of
the T₀ topologies are clique counts. All topologies give in addition at least the integers from 2 to
`n + 1`, and at most the clique counts and the integers from 2 to `n`. -/
theorem inclusions {n : ℕ} (hn : 1 ≤ n) :
    T₀ n = {k | ∃ P : PartialOrder (Fin n), antichainCount P = k} ∧
    T n = (⋃ i ∈ Set.Icc 1 n, T₀ i) ∧
    T₀ n ⊆ (spectrum n : Set ℕ) ∧
    T₀ n ∪ Set.Icc 2 (n+1) ⊆ T n ∧
    T n ⊆ (spectrum n : Set ℕ) ∪ Set.Icc 2 n := by
  exact ⟨CliqueTopology.T₀_eq n, CliqueTopology.T_eq hn, CliqueTopology.T₀_sub n, CliqueTopology.T_sup hn,
    CliqueTopology.T_sub hn⟩

#print axioms inclusions

/-! ## The first run, the residues and the first missing number -/

/-- The largest `t` such that every integer from `a` to `t` lies in `A`. -/
def runEnd (A : Set ℕ) (a : ℕ) : ℕ := sSup {t | ∀ y, a ≤ y → y ≤ t → y ∈ A}

/-- The largest `b` such that `A` meets every residue class modulo `2^b`. -/
def width (A : Set ℕ) : ℕ := sSup {b | ∀ y : ℕ, ∃ x ∈ A, x ≡ y [MOD 2^b]}

/-- The least integer `k ≥ 2` that is not the number of open sets of a topology on `n` points. -/
def firstMissing (n : ℕ) : ℕ := sInf {k | 2 ≤ k ∧ k ∉ T n}

/-- The four numbers `I₀(n)`, `I_T(n)`, `ρ₀(n)`, `ρ_T(n)` of the paper and `f(n)` exist, so the
definitions mean what they say. The runs begin at the least elements `n + 1` and `2`. -/
theorem readings {n : ℕ} (hn : 1 ≤ n) :
    (IsLeast (T₀ n) (n+1) ∧
      IsGreatest {t | ∀ y, n+1 ≤ y → y ≤ t → y ∈ T₀ n} (runEnd (T₀ n) (n+1)) ∧
      IsGreatest {b | ∀ y : ℕ, ∃ x ∈ T₀ n, x ≡ y [MOD 2^b]} (width (T₀ n))) ∧
    (IsLeast (T n) 2 ∧
      IsGreatest {t | ∀ y, 2 ≤ y → y ≤ t → y ∈ T n} (runEnd (T n) 2) ∧
      IsGreatest {b | ∀ y : ℕ, ∃ x ∈ T n, x ≡ y [MOD 2^b]} (width (T n))) ∧
    IsLeast {k | 2 ≤ k ∧ k ∉ T n} (firstMissing n) ∧ firstMissing n = runEnd (T n) 2 + 1 := by
  exact CliqueTopology.readings hn

#print axioms readings

/-! ## The law -/

def L (n : ℕ) : ℝ := logb 2 n
def u (n : ℕ) : ℝ := logb 2 (L n)
def v (n : ℕ) : ℝ := logb 2 (u n)

/-- The sequence d equals L²/(2(u - v + O(1))), and also L²/(2u) + L²v/(2u²) + O(L²/u²). -/
def HasForm (d : ℕ → ℝ) : Prop :=
  (∃ e : ℕ → ℝ, e =O[atTop] (fun _ => (1:ℝ)) ∧
    ∀ᶠ n : ℕ in atTop, d n = (L n)^2/(2*(u n - v n + e n))) ∧
  (fun n => d n - (L n)^2/(2*u n) - (L n)^2*v n/(2*(u n)^2)) =O[atTop] fun n => (L n)^2/(u n)^2

/-- The theorem on finite topologies. Each of the six deficits has the same form as those of the
clique counts. -/
theorem topologies :
    HasForm (fun n => n - logb 2 (T₀ n).ncard) ∧
    HasForm (fun n => n - logb 2 (runEnd (T₀ n) (n+1))) ∧
    HasForm (fun n => (n:ℝ) - width (T₀ n)) ∧
    HasForm (fun n => n - logb 2 (T n).ncard) ∧
    HasForm (fun n => n - logb 2 (runEnd (T n) 2)) ∧
    HasForm (fun n => (n:ℝ) - width (T n)) := by
  exact CliqueTopology.topologies

#print axioms topologies

/-! ## An interval of sizes -/

/-- The constant `e` of the theorem on the interval. -/
def orderOverhead (s g : ℕ) : ℕ := 2*g + 10*2^s - 9

/-- The constant `Q` of the theorem on the interval. The quotient is rounded down. -/
def orderReserve (s g N : ℕ) : ℕ :=
  N*(N+s+2*orderOverhead s g)/(2*s) + 2*(N+orderOverhead s g) + (2*s+1)*(2*s+3*g+18) + 412*g + 647

/-- Let `s`, `g`, `N` be positive with `N ≤ 2^g` and `n ≤ 2^N`. Every integer `y > n` whose binary
logarithm, rounded down, is at most `n - Q` is the number of antichains of an order on `n` points. -/
theorem order_interval {s g N n : ℕ} (hs : 0 < s) (hg : 0 < g) (hN : 0 < N) (hNg : N ≤ 2^g)
    (hn : n ≤ 2^N) {y : ℕ} (hy : n < y) (room : Nat.log 2 y + orderReserve s g N ≤ n) :
    ∃ P : PartialOrder (Fin n), antichainCount P = y := by
  exact CliqueTopology.order_interval hs hg hN hNg hn hy room

#print axioms order_interval

/-- The first missing number of open sets. The difference between `n` and the binary logarithm of this
number has the same form as the six deficits. The number itself is larger than `2^(n-Q)` for all
`s`, `g`, `N` and `n` as in `order_interval`, with `n` at least one. The exponent is a real number
and can be negative. -/
theorem first_size :
    HasForm (fun n => n - logb 2 (firstMissing n)) ∧
    ∀ s g N n : ℕ, 0 < s → 0 < g → 0 < N → 0 < n → N ≤ 2^g → n ≤ 2^N →
      (2:ℝ)^((n:ℝ) - orderReserve s g N) < firstMissing n := by
  exact CliqueTopology.first_size

#print axioms first_size

end FiniteMath.Verification.CliqueTopologies
