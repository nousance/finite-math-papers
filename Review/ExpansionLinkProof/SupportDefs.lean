module

public import Review.ExpansionProof.Partition
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fin.VecNotation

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

end FiniteMath.Verification.ExpansionLinkSupport
end
