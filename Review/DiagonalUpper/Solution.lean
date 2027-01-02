module

public import Review.DiagonalUpperProof.Blocks
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! # Tables with the most diagonals

Companion to Paper 8 (Forbidding loops in a dense regular digraph), Proposition 4.1. A regular table is a binary m x n
matrix with d = δn ones in every row and e = δm ones in every column, so 1/δ = n/d. (d)_e is the falling factorial.
The paper's words "after permutation" are expressed by labels: row i and column j get a block number, every number is
used by e rows and d columns, and the ones are the pairs with equal numbers. -/

noncomputable section
namespace FiniteMath.Verification.DiagonalUpper
open Finset
open scoped Nat Classical

/-- All row sums are d and all column sums are e. -/
def Regular {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | H i j = true} = d) ∧ ∀ j, #{i | H i j = true} = e

/-- The number of injections that choose a one in each row. -/
def inj {m n : ℕ} (H : Fin m → Fin n → Bool) : ℕ :=
  #{f : Fin m → Fin n | Function.Injective f ∧ ∀ i, H i (f i) = true}

/-- Disjoint complete bipartite blocks of e rows and d columns each. -/
def Blocks {m n : ℕ} (d e : ℕ) (H : Fin m → Fin n → Bool) : Prop :=
  ∃ (q : ℕ) (ρ : Fin m → Fin q) (κ : Fin n → Fin q),
    (∀ b, #{i | ρ i = b} = e) ∧ (∀ b, #{j | κ j = b} = d) ∧ ∀ i j, H i j = true ↔ ρ i = κ j

open _root_.DiagonalUpper in
/-- The same table for the proof modules, with e >= 1 and e <= d. -/
lemma table {m n d e : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hd : 1 ≤ d) {H : Fin m → Fin n → Bool} (h : Regular d e H) :
    Bireg d e (fun i j => H i j = true) ∧ 1 ≤ e ∧ e ≤ d := by
  have b : Bireg d e (fun i j => H i j = true) := by
    constructor
    · intro i; convert h.1 i
    · intro j; convert h.2 j
  have c := b.count
  simp only [Fintype.card_fin] at c
  refine ⟨b, Nat.one_le_iff_ne_zero.2 fun e0 => ?_, ?_⟩
  · subst e0
    have : 0 < m * d := Nat.mul_pos hm hd
    omega
  · by_contra k
    have : m * d < n * e := by
      calc m * d ≤ n * d := Nat.mul_le_mul_right _ hmn
        _ < n * e := Nat.mul_lt_mul_of_pos_left (not_le.1 k) (by omega)
    omega

lemma inj_eq {m n : ℕ} (H : Fin m → Fin n → Bool) : inj H = #(_root_.DiagonalUpper.full fun i j => H i j = true) := by
  unfold inj _root_.DiagonalUpper.full; congr!

/-- The bound. -/
theorem upper {m n d e : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H) :
    (inj H : ℝ) ≤ (d.descFactorial e : ℝ) ^ ((n : ℝ) / d) := by
  obtain ⟨b, he, ed⟩ := table hm hmn hd h
  have := _root_.DiagonalUpper.upper b hd he ed
  rwa [Fintype.card_fin, ← inj_eq] at this

/-- The case of equality. -/
theorem equality {m n d e : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H) :
    (inj H : ℝ) = (d.descFactorial e : ℝ) ^ ((n : ℝ) / d) ↔ Blocks d e H := by
  obtain ⟨b, he, ed⟩ := table hm hmn hd h
  have := _root_.DiagonalUpper.equality b hd he ed
  rw [Fintype.card_fin, ← inj_eq] at this
  rw [this]
  unfold Blocks _root_.DiagonalUpper.Blocks
  congr!

/-- Equality requires that 1/δ = n/d is an integer. -/
theorem equality_integral {m n d e : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hd : 1 ≤ d) (H : Fin m → Fin n → Bool) (h : Regular d e H)
    (eq : (inj H : ℝ) = (d.descFactorial e : ℝ) ^ ((n : ℝ) / d)) : d ∣ n := by
  obtain ⟨q, ρ, κ, -, h2, -⟩ := (equality hm hmn hd H h).1 eq
  have := _root_.DiagonalUpper.blocks_width (d := d) (κ := κ) (fun b => by convert h2 b)
  rw [Fintype.card_fin] at this
  exact ⟨q, by rw [this, mul_comm]⟩

end FiniteMath.Verification.DiagonalUpper
