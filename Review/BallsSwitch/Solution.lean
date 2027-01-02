module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Review.BallsSwitchProof.Final

@[expose] public section

/-! # Exact counts after one switched rectangle

Companion to Paper 8, The largest rank balls in regular binary matrices, Section 6.2 (exact switch
counts and the error in (4)). The order is n = 2h. The table X₀ has two all-one diagonal blocks
of side h. For even j = 2k the table X_j comes from X₀ by turning over a j × 2 rectangle with half its
rows and half its columns in each block. -/

noncomputable section
namespace FiniteMath.Verification.BallsSwitch
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- B_r(X): the tables with the individual line sums of X at rank distance at most r from X. -/
def ball {n : ℕ} (r : ℕ) (X : Table n) : ℕ :=
  #{Y : Table n | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧
    (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧ (difference Y X).rank ≤ r}

/-- X₀: two all-one diagonal blocks of side h. -/
def blocks (h : ℕ) : Table (2 * h) := fun i j => decide ((i : ℕ) < h ↔ (j : ℕ) < h)

/-- X₀ with the rectangle I × J turned over. -/
def switched (h : ℕ) (I J : Finset (Fin (2 * h))) : Table (2 * h) :=
  fun i j => if i ∈ I ∧ j ∈ J then !blocks h i j else blocks h i j

/-- A set of 2k lines, half of them in each block. -/
def Half (h k : ℕ) (S : Finset (Fin (2 * h))) : Prop :=
  #{i ∈ S | i.val < h} = k ∧ #{i ∈ S | ¬ i.val < h} = k

/-- c_s = binom(s, s/2) - 1. -/
def c (s : ℕ) : ℤ := (s.choose (s / 2) : ℤ) - 1

/-- a_s = c_s + c_(n-s). -/
def a (n s : ℕ) : ℤ := c s + c (n - s)

/-- B₁(X_j) = 1 + c_n (a_j + a_2) - a_j a_2 with n = 2h and j = 2k. -/
theorem switch_count (h k : ℕ) (I J : Finset (Fin (2 * h))) (hI : Half h k I) (hJ : Half h 1 J) :
    (ball 1 (switched h I J) : ℤ) =
      1 + c (2 * h) * (a (2 * h) (2 * k) + a (2 * h) 2) - a (2 * h) (2 * k) * a (2 * h) 2 := BallsSw.count h k 1 I J hI hJ

/-- The three counts in order eight. -/
theorem order_eight (k : ℕ) (I J : Finset (Fin (2 * 4))) (hI : Half 4 k I) (hJ : Half 4 1 J) :
    (k = 0 → ball 1 (switched 4 I J) = 4762) ∧ (k = 1 → ball 1 (switched 4 I J) = 2361) ∧
      (k = 2 → ball 1 (switched 4 I J) = 1871) := BallsSw.eight k I J hI hJ

/-- B₁(X₂) / B₁(X₀) = 7/16 + 3/(8n) + O(1/n²) for n = 2h. -/
theorem switch_ratio : ∃ C : ℝ, ∀ (h : ℕ) (I J : Finset (Fin (2 * h))), Half h 1 I → Half h 1 J →
    |(ball 1 (switched h I J) : ℝ) / ball 1 (blocks h) - (7 / 16 + 3 / (8 * (2 * h : ℕ)))| ≤
      C / ((2 * h : ℕ) : ℝ) ^ 2 := ⟨17, fun h I J hI hJ => BallsSw.ratio h I J hI hJ⟩

end FiniteMath.Verification.BallsSwitch
