module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Review.BallsLeadersProof.Main

@[expose] public section

/-! # The three largest rank balls among half-full tables

Companion to Paper 8, The largest rank balls in regular binary matrices, Theorem 1.1. The order n is even
and all line sums are n/2. B_r(X) is the number of binary tables Y with the individual line sums of X and
rank(Y - X) at most r, X itself included. Nothing is assumed. -/

noncomputable section
namespace FiniteMath.Verification.BallsLeaders
open Finset Matrix
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- Y - X as a real matrix. -/
def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- The tables with the individual line sums of X at rank distance at most r from X. Their number
is B_r(X). -/
def ball {n : ℕ} (r : ℕ) (X : Table n) : Finset (Table n) :=
  {Y : Table n | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧
    (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧ (difference Y X).rank ≤ r}

/-- Every line is half full. -/
def Half {n : ℕ} (X : Table n) : Prop :=
  (∀ i, 2 * #{j | X i j = true} = n) ∧ ∀ j, 2 * #{i | X i j = true} = n

/-- Two all-one diagonal blocks of side n/2 and zeros elsewhere. -/
def center (n : ℕ) : Table n := fun i j => decide (i.val < n / 2 ↔ j.val < n / 2)

/-- X_j for even j: in X₀ = X 0 turn over the j × 2 rectangle of the first j/2 rows and the first
column of each block. -/
def X (n j : ℕ) : Table n := fun i k =>
  if i.val % (n / 2) < j / 2 ∧ k.val % (n / 2) < 1 then !center n i k else center n i k

/-- Equal up to permutations of the rows and of the columns. -/
def Same {n : ℕ} (Y Z : Table n) : Prop := ∃ e f : Equiv.Perm (Fin n), ∀ i j, Y i j = Z (e i) (f j)

/-- Equal up to row and column permutations and transposition. -/
def Equivalent {n : ℕ} (Y Z : Table n) : Prop := Same Y Z ∨ Same (fun j i => Y i j) Z

/-- The right side of the first equivalent in (1). -/
def leading (r n : ℕ) : ℝ :=
  (2 - if r = 1 then 1 else 0) / r.factorial * (((r : ℝ) + 1) ^ (((r : ℝ) + 1) / 2) / (Real.pi * n) ^ r) *
    (((r : ℝ) + 1) * 2 ^ r) ^ n

/-- Theorem 1.1, the order of the centers. For all large even n the tables X₀, X₂, X₄ are half full, their
balls have the three largest distinct sizes in this order, and these sizes occur only at them, up to row
and column permutations and transposition. -/
theorem three_largest {r : ℕ} (hr : 1 ≤ r) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    Half (X n 0) ∧ Half (X n 2) ∧ Half (X n 4) ∧
    #(ball r (X n 2)) < #(ball r (X n 0)) ∧ #(ball r (X n 4)) < #(ball r (X n 2)) ∧
    ∀ Y : Table n, Half Y →
      (#(ball r Y) = #(ball r (X n 0)) ↔ Equivalent Y (X n 0)) ∧
      (#(ball r Y) = #(ball r (X n 2)) ↔ Equivalent Y (X n 2)) ∧
      (#(ball r Y) = #(ball r (X n 4)) ↔ Equivalent Y (X n 4)) ∧
      (#(ball r Y) = #(ball r (X n 0)) ∨ #(ball r Y) = #(ball r (X n 2)) ∨ #(ball r Y) = #(ball r (X n 4)) ∨
        #(ball r Y) < #(ball r (X n 4))) := by
  obtain ⟨N, h⟩ := _root_.BallsLeaders.three hr
  refine ⟨2 * N, fun n hn ev => ?_⟩
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp ev
  obtain ⟨⟨a0, a2, a4⟩, b2, b4, c⟩ := h m (by omega)
  have eqv {Y Z : Table (2 * m)} (g : Equivalent Y Z) : #(ball r Y) = #(ball r Z) := _root_.BallsLeaders.ball_equivalent g
  have b2 : #(ball r (X (2 * m) 2)) < #(ball r (X (2 * m) 0)) := b2
  have b4 : #(ball r (X (2 * m) 4)) < #(ball r (X (2 * m) 2)) := b4
  refine ⟨a0, a2, a4, b2, b4, fun Y hY => ?_⟩
  have c : Equivalent Y (X (2 * m) 0) ∨ Equivalent Y (X (2 * m) 2) ∨ Equivalent Y (X (2 * m) 4) ∨
    #(ball r Y) < #(ball r (X (2 * m) 4)) := c Y hY
  refine ⟨⟨fun g => ?_, eqv⟩, ⟨fun g => ?_, eqv⟩, ⟨fun g => ?_, eqv⟩, ?_⟩
  · rcases c with c | c | c | c
    · exact c
    · have := eqv c; omega
    · have := eqv c; omega
    · omega
  · rcases c with c | c | c | c
    · have := eqv c; omega
    · exact c
    · have := eqv c; omega
    · omega
  · rcases c with c | c | c | c
    · have := eqv c; omega
    · have := eqv c; omega
    · exact c
    · omega
  · rcases c with c | c | c | c
    exacts [.inl (eqv c), .inr (.inl (eqv c)), .inr (.inr (.inl (eqv c))), .inr (.inr (.inr c))]

/-- Theorem 1.1, display (1), first part: the size of the largest ball, along the even orders n = 2h. -/
theorem first_limit {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun h : ℕ => (#(ball r (X (2 * h) 0)) : ℝ) / leading r (2 * h)) Filter.atTop (nhds 1) := _root_.BallsLeaders.limit_center hr

/-- Theorem 1.1, display (1), second part. -/
theorem second_limit {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun h : ℕ => (#(ball r (X (2 * h) 2)) : ℝ) / #(ball r (X (2 * h) 0))) Filter.atTop
      (nhds (((r : ℝ) ^ 2 + 11 * r + 16) / (16 * ((r : ℝ) + 1) ^ 2))) := by
  rw [← BallsRect.z_two r]; exact _root_.BallsLeaders.limit_turned hr 1

/-- The choice of the rectangle does not matter: turn over any 2k rows, half of them in each block, against
any two columns, one in each block. The result is X_j with j = 2k up to permutations. -/
theorem any_rectangle {h k : ℕ} (hk : k ≤ h) (I J : Finset (Fin (2 * h)))
    (hI : #{i ∈ I | i.val < h} = k) (hI' : #{i ∈ I | ¬ i.val < h} = k)
    (hJ : #{j ∈ J | j.val < h} = 1) (hJ' : #{j ∈ J | ¬ j.val < h} = 1) :
    Same (fun i j => if i ∈ I ∧ j ∈ J then !center (2 * h) i j else center (2 * h) i j) (X (2 * h) (2 * k)) := _root_.BallsLeaders.any_rect hk I J hI hI' hJ hJ'

end FiniteMath.Verification.BallsLeaders
