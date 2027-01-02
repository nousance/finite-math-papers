module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.BallsOuterProof.Outer

@[expose] public section

/-! # The largest ball of radius one outside the middle range of degrees

Companion to Paper 8, The largest rank balls in regular binary matrices, Theorem 6.1: the comparison
(9) in the outer cases d ≤ n/3 and d = n/2, and the two remarks after the theorem. M(n, d) is the
largest B₁(X) over the squares X of order n with every line sum d. The middle range n/3 < d < n/2 is
not covered. -/

noncomputable section
namespace FiniteMath.Verification.BallsOuter
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

def row {n : ℕ} (X : Table n) (i : Fin n) : Finset (Fin n) := univ.filter (fun j => X i j = true)
def col {n : ℕ} (X : Table n) (j : Fin n) : Finset (Fin n) := univ.filter (fun i => X i j = true)

/-- Every line sum is d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, (row X i).card = d) ∧ (∀ j, (col X j).card = d)

def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- B_r(X): the tables with the individual line sums of X at rank distance at most r from X. -/
def ball {n : ℕ} (r : ℕ) (X : Table n) : ℕ :=
  #{Y : Table n | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧
    (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧ (difference Y X).rank ≤ r}

/-- M(n, d), the largest ball of radius one. -/
def M (n d : ℕ) : ℕ := (univ.filter fun X : Table n => Regular X d).sup fun X => ball 1 X

/-- The right side of (8): (nq / 2d²) (binom(2d, d) - 1)² with q = n - d. -/
def bound (n d : ℕ) : ℝ := n * (n - d) / (2 * d ^ 2) * ((Nat.choose (2 * d) d : ℝ) - 1) ^ 2

/-- (9) with G = 4 d log 2, for 3 d ≤ n and for n = 2 d, with absolute constants. -/
theorem outer_cases : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n d : ℕ, 0 < d → (3 * d ≤ n ∨ n = 2 * d) →
    c * ((n : ℝ) ^ 2 / d ^ 3 * Real.exp (4 * d * Real.log 2)) ≤ M n d - 1 ∧
      (M n d : ℝ) - 1 ≤ C * ((n : ℝ) ^ 2 / d ^ 3 * Real.exp (4 * d * Real.log 2)) := by
  refine ⟨1 / 256, 1 / 6, by norm_num, by norm_num, fun n d hd hn => ?_⟩
  have h : (M n d : ℝ) = 1 + BallsFin.top n d := by
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) (BallsFin.M_eq (n := n) (d := d) hd (by omega))
  rw [h, add_sub_cancel_left]
  exact BallsFin.outer hd hn

/-- At n = 2 d the exact answer. -/
theorem half_density {d : ℕ} (hd : 0 < d) :
    (M (2 * d) d : ℝ) = 1 + ((Nat.choose (2 * d) d : ℝ) - 1) ^ 2 := by
  have h : (M (2 * d) d : ℝ) = 1 + BallsFin.top (2 * d) d := by
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) (BallsFin.M_eq (n := 2 * d) (d := d) hd (by omega))
  rw [h, BallsFin.half_exact hd]

/-- The upper bound (8) is attained up to a factor 1 - 4 d / n, so it is asymptotically sharp for
d = o(n). -/
theorem sharp_for_small_degree {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    (1 - 4 * d / n) * bound n d ≤ M n d - 1 ∧ (M n d : ℝ) - 1 ≤ bound n d := by
  have h : (M n d : ℝ) = 1 + BallsFin.top n d := by
    exact_mod_cast congrArg (Nat.cast (R := ℝ)) (BallsFin.M_eq (n := n) (d := d) hd hn)
  rw [h, add_sub_cancel_left]
  exact ⟨BallsFin.sharp hd hn, BallsFin.top_upper hd hn⟩

end FiniteMath.Verification.BallsOuter
