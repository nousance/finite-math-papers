module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-! # The largest sign sections are signed set partitions

A space of allowed columns is a real subspace `V` of `ℝ^m`. It is maximal at codimension `k`
when it contains `2^(m-k)` sign vectors. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkSupport

open Finset Module
open scoped Classical

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

/-- The sign vectors in `V`. -/
def accepted (V : Space m) : Finset (Fin m → Bool) := univ.filter fun y => signs y ∈ V

def Maximal (k : ℕ) (V : Space m) : Prop := finrank ℝ V + k = m ∧ (accepted V).card = 2^(m-k)

/-- The coordinates `i` and `j` are equal on all of `V`, or opposite on all of `V`. -/
def Same (V : Space m) (i j : Fin m) : Prop := (∀ x ∈ V, x i = x j) ∨ (∀ x ∈ V, x i = -x j)

/-- A set partition of the labels with relative signs. `least i` is the least label in the block
of `i`, and `agrees i` tells whether `i` has the sign of that label. -/
@[ext] structure SignedPartition (m : ℕ) where
  least : Fin m → Fin m
  agrees : Fin m → Bool
  least_le : ∀ i, least i ≤ i
  least_least : ∀ i, least (least i) = least i
  agrees_least : ∀ i, agrees (least i) = true

namespace SignedPartition

def blocks (S : SignedPartition m) : ℕ := (univ.image S.least).card

/-- The vectors that repeat or negate the entry at the least label of each block. -/
def space (S : SignedPartition m) : Space m where
  carrier := {x | ∀ i, x i = signs S.agrees i * x (S.least i)}
  add_mem' hx hy i := by simp only [Pi.add_apply, hx i, hy i, mul_add]
  zero_mem' i := by simp
  smul_mem' c x hx i := by simp only [Pi.smul_apply, smul_eq_mul, hx i, mul_left_comm]

end SignedPartition

/-- A label is active when its coordinate vector lies outside `V`. -/
def active (V : Space m) : Finset (Fin m) := univ.filter fun i => Pi.single i (1:ℝ) ∉ V

/-- The nonsingleton blocks are `k` disjoint pairs. -/
def Pairs (k : ℕ) (V : Space m) : Prop :=
  ∃ e : Fin k × Bool ↪ Fin m, ∀ i j, i ≠ j → (Same V i j ↔ ∃ a b, i = e (a, b) ∧ j = e (a, !b))

/-- The chance that independent lazy steps `1, -1, 0` with probabilities `p, p, 1-2p` lie in `V`. -/
def lazy (p : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if (fun i => ![(0:ℝ),1,-1] (y i)) ∈ V then ∏ i, ![1-2*p,p,p] (y i) else 0

def fair (V : Space m) : ℝ := ((accepted V).card : ℝ) / 2^m

/-- The space of three equal or opposite coordinates. -/
def tripleSpace (e : Fin 3 ↪ Fin m) (s t : ℝ) : Space m where
  carrier := {x | x (e 1) = s * x (e 0) ∧ x (e 2) = t * x (e 0)}
  add_mem' hx hy := by simp only [Set.mem_ofPred_eq, Pi.add_apply, hx.1, hx.2, hy.1, hy.2, mul_add, and_self]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, hx.1, hx.2, mul_left_comm, and_self]

/-- The space of two disjoint pairs of equal or opposite coordinates. -/
def pairsSpace (e : Fin 4 ↪ Fin m) (s t : ℝ) : Space m where
  carrier := {x | x (e 1) = s * x (e 0) ∧ x (e 3) = t * x (e 2)}
  add_mem' hx hy := by simp only [Set.mem_ofPred_eq, Pi.add_apply, hx.1, hx.2, hy.1, hy.2, mul_add, and_self]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, hx.1, hx.2, mul_left_comm, and_self]

/-- A space is maximal exactly when it comes from a signed partition with `m-k` blocks,
and the partition is then unique. -/
theorem maximal_iff_partition (m k : ℕ) (V : Space m) :
    Maximal k V ↔ ∃! S : SignedPartition m, S.blocks + k = m ∧ S.space = V := by
  sorry

/-- The space of a signed partition is spanned by its sign vectors. Two labels lie in one block
exactly when their coordinates are equal or opposite on the space. -/
theorem partition_space (m : ℕ) (S : SignedPartition m) :
    Submodule.span ℝ (signs '' (accepted S.space : Set (Fin m → Bool))) = S.space ∧
      ∀ i j, Same S.space i j ↔ S.least i = S.least j := by
  sorry

/-- There are `2^k S(m,m-k)` maximal spaces. -/
theorem number_of_spaces (m k : ℕ) (hk : k ≤ m) :
    {V : Space m | Maximal k V}.ncard = 2^k * Nat.stirlingSecond m (m-k) := by
  sorry

/-- In independent fair sign columns every maximal space of codimension `k` has the same chance
`2^(-k n)` of containing all `n` columns. -/
theorem equal_chance (m n k : ℕ) (V : Space m) (hV : Maximal k V) :
    ((univ.filter fun x : Fin n → Fin m → Bool => ∀ j, signs (x j) ∈ V).card : ℝ) / 2^(m*n) =
      (1/2)^(k*n) := by
  sorry

/-- The lazy bound at a maximal space, for `0 < p ≤ 1/32`. Equality means `2k` active labels,
equivalently that the nonsingleton blocks are `k` disjoint pairs. An active label is one that
shares its block.
At `p = 0` equality always holds. -/
theorem lazy_equality (m k : ℕ) (V : Space m) (hV : Maximal k V) :
    (∀ p : ℝ, 0 < p → p ≤ 1/32 →
      ((1-2*p)^2 + 2*p^2)^k ≤ lazy p V ∧
      (lazy p V = ((1-2*p)^2 + 2*p^2)^k ↔ (active V).card = 2*k)) ∧
    ((active V).card = 2*k ↔ Pairs k V) ∧
    (∀ i, i ∈ active V ↔ ∃ j ≠ i, Same V i j) ∧
    lazy 0 V = ((1-2*0)^2 + 2*0^2)^k := by
  sorry

/-- A triple and two disjoint pairs have the same fair mass. Their lazy masses differ by
`2p(1-2p)(1-3p)^2`, which is zero only at `p = 0`, `1/3` and `1/2`. -/
theorem strict_example (m : ℕ) (e : Fin 3 ↪ Fin m) (f : Fin 4 ↪ Fin m) (s t u v : ℝ)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    fair (tripleSpace e s t) = 1/4 ∧ fair (pairsSpace f u v) = 1/4 ∧
      ∀ p : ℝ, lazy p (tripleSpace e s t) = (1-2*p)^3 + 2*p^3 ∧
        lazy p (pairsSpace f u v) = ((1-2*p)^2 + 2*p^2)^2 ∧
        lazy p (tripleSpace e s t) - lazy p (pairsSpace f u v) = 2*p*(1-2*p)*(1-3*p)^2 := by
  sorry

end FiniteMath.Verification.ExpansionLinkSupport
end
