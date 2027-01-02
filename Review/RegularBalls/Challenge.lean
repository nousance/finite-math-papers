module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! # The largest rank-one neighborhoods of binary tables

Paper 8, The largest rank balls in regular binary matrices, Theorem 6.1.
We count nontrivial moves. The ball itself contains the center as well. -/

noncomputable section
namespace FiniteMath.Verification.RegularBalls

open Finset
open scoped Classical

abbrev Board (ι : Type) := ι → ι → Bool

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def row (X : Board ι) (i : ι) : Finset ι := univ.filter (fun j => X i j = true)
def col (X : Board ι) (j : ι) : Finset ι := univ.filter (fun i => X i j = true)

def Regular (X : Board ι) (d : ℕ) : Prop :=
  (∀ i, (row X i).card = d) ∧ (∀ j, (col X j).card = d)

def Blocks (X : Board ι) : Prop :=
  ∀ i j, row X i = row X j ∨ Disjoint (row X i) (row X j)

def realTable (X : Board ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if X i j then 1 else 0

def changes (X : Board ι) (d : ℕ) : Finset (Board ι) :=
  univ.filter fun Y => Regular Y d ∧ Y ≠ X ∧ (realTable Y - realTable X).rank ≤ 1

/-- The sharp upper bound for nontrivial real rank-one changes at fixed margins. -/
theorem radius_one (X : Board ι) (d : ℕ) (hd : 0 < d) (hX : Regular X d) :
    2 * d ^ 2 * (changes X d).card ≤
      Fintype.card ι * (Fintype.card ι - d) * (Nat.choose (2*d) d - 1) ^ 2 := by
  sorry

/-- The bound is attained precisely when the row supports coincide or are disjoint. -/
theorem radius_one_eq (X : Board ι) (d : ℕ) (hd : 0 < d) (hX : Regular X d) :
    2 * d ^ 2 * (changes X d).card =
      Fintype.card ι * (Fintype.card ι - d) * (Nat.choose (2*d) d - 1) ^ 2 ↔
      Blocks X := by
  sorry

/-- With positive degree the equal-or-disjoint condition forces divisibility. -/
theorem blocks_dvd (X : Board ι) (d : ℕ) (hd : 0 < d) (hX : Regular X d)
    (hb : Blocks X) : d ∣ Fintype.card ι := by
  sorry

/-- For every positive divisor there is a center attaining the bound. -/
theorem extremizer (n d : ℕ) (hd : 0 < d) (h : d ∣ n) :
    ∃ X : Board (Fin n), Regular X d ∧
      2 * d ^ 2 * (changes X d).card = n * (n - d) * (Nat.choose (2*d) d - 1) ^ 2 := by
  sorry

end FiniteMath.Verification.RegularBalls
