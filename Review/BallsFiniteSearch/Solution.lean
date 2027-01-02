module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Bounds.Basic
public import Review.BallsFiniteSearchProof.Final

@[expose] public section

/-! # A search whose size depends only on the degree

Companion to Paper 8, The largest rank balls in regular binary matrices, Corollary 6.3 and the
display (11) in its proof. M(n, d) is the largest B₁(X) over the squares X of order n with every line
sum d. The number of bit operations is not formalized. -/

noncomputable section
namespace FiniteMath.Verification.BallsFiniteSearch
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

/-- Row i belongs to an all-one square of side d. -/
def InFullBlock {n : ℕ} (X : Table n) (d : ℕ) (i : Fin n) : Prop :=
  ∃ I J : Finset (Fin n), #I = d ∧ #J = d ∧ i ∈ I ∧ ∀ i' ∈ I, ∀ j ∈ J, X i' j = true

/-- t full blocks of side d along the diagonal, then the remainder Y, and zeros elsewhere. -/
def withBlocks (d t : ℕ) {m : ℕ} (Y : Table m) : Table (t * d + m) := fun i j =>
  Fin.addCases (fun a => Fin.addCases (fun b => decide (a.val / d = b.val / d)) (fun _ => false) j)
    (fun a => Fin.addCases (fun _ => false) (fun b => Y a b) j) i

/-- The nonempty all-one rectangles of Y. -/
def rects {n : ℕ} (Y : Table n) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter fun p => p.1.Nonempty ∧ p.2.Nonempty ∧ ∀ i ∈ p.1, ∀ j ∈ p.2, Y i j = true

/-- F_Y: an a × b rectangle has weight binom(d, a) binom(d, b). -/
def F {n : ℕ} (Y : Table n) (d : ℕ) : ℕ := ∑ p ∈ rects Y, d.choose #p.1 * d.choose #p.2

/-- The exact nonzero count (11) after adjoining t full blocks. -/
theorem residual {d : ℕ} (hd : 0 < d) {m : ℕ} (Y : Table m) (hY : Regular Y d) (t : ℕ) :
    Regular (withBlocks d t Y) d ∧ ball 1 (withBlocks d t Y) - 1 =
      t.choose 2 * ((2 * d).choose d - 1) ^ 2 + t * F Y d + (ball 1 Y - 1) := by
  have e : F Y d = BallsFin.F Y d :=
    Finset.sum_congr (by ext; simp only [rects, BallsFin.rects, mem_filter]) (fun _ _ => rfl)
  have w : withBlocks d t Y = BallsFin.withBlocks d t Y := BallsFin.wb_eq d t Y
  rw [e, w]
  exact BallsFin.residual hd Y hY t

/-- It suffices to search the remainder squares of order below 100 d without a full block. -/
theorem finite_search {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : d ≤ n) :
    IsGreatest {c | ∃ (t m : ℕ) (Y : Table m), n = t * d + m ∧ m < 100 * d ∧ Regular Y d ∧
      (∀ i, ¬ InFullBlock Y d i) ∧ c = ball 1 (withBlocks d t Y)} (M n d) := by
  have w : @withBlocks = @BallsFin.withBlocks := by
    funext d t m Y; exact BallsFin.wb_eq d t Y
  rw [w]
  exact BallsFin.maximum hd hn

/-- In each residue class modulo d the answer is eventually a quadratic polynomial in ⌊n/d⌋. -/
theorem eventually_quadratic {d : ℕ} (hd : 0 < d) {r : ℕ} (hr : r < d) :
    ∃ (b c : ℝ) (h₀ : ℕ), ∀ h : ℕ, h₀ ≤ h → (M (h * d + r) d : ℝ) =
      (((2 * d).choose d : ℝ) - 1) ^ 2 / 2 * h ^ 2 + b * h + c := BallsFin.quadratic hd hr

end FiniteMath.Verification.BallsFiniteSearch
