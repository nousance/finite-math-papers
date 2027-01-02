module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Review.BallsTwoTablesProof.Tables

@[expose] public section

/-! # Two tables of order twelve

Companion to Paper 8, The largest rank balls in regular binary matrices, the figure in Section 7.3 and the first
sentence of Section 8. Both tables have order 12 and line sum five. The prescribed square consists of the
first eight rows and columns, with sign classes 4 + 4 and 5 + 3. The rectangle that guarantees more moves
gives the smaller ball. -/

noncomputable section
namespace FiniteMath.Verification.BallsTwoTables
open Finset
open scoped Classical

open Matrix

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- Y - X as a real matrix. -/
def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- The tables with the individual line sums of X at rank distance at most r from X. Their number
is B_r(X). -/
def ball {n : ℕ} (r : ℕ) (X : Table n) : Finset (Table n) :=
  {Y : Table n | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧
    (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧ (difference Y X).rank ≤ r}

/-- The changes of the table inside the first eight rows and columns: the moves, other than leaving the table
alone, which change no other cell. -/
def inside (X : Table 12) : Finset (Table 12) :=
  {Y : Table 12 | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧ (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧
    (difference Y X).rank ≤ 1 ∧ Y ≠ X ∧ ∀ i j : Fin 12, ¬ (i.val < 8 ∧ j.val < 8) → Y i j = X i j}

/-- Every line sum is d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

/-- Equal classes, 4 + 4. -/
def equalOnes : Matrix (Fin 12) (Fin 12) ℕ :=
  !![0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1;
     1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0;
     1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0;
     1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0;
     1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1;
     1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0;
     0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1;
     0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1;
     0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1]

/-- Unequal classes, 5 + 3. -/
def unequalOnes : Matrix (Fin 12) (Fin 12) ℕ :=
  !![0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0;
     1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1;
     1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0;
     0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1;
     0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1]

def equalClasses : Table 12 := fun i j => equalOnes i j == 1
def unequalClasses : Table 12 := fun i j => unequalOnes i j == 1

/-- 4,761 moves inside the square and 11,119 moves in all; the center counts too. -/
theorem equal_classes : Regular equalClasses 5 ∧ #(ball 1 equalClasses) = 1 + 11119 ∧ #(inside equalClasses) = 4761 := by
  have e : equalClasses = BallsTwo.table BallsTwo.m1 := by
    have : ∀ i j, equalClasses i j = BallsTwo.table BallsTwo.m1 i j := by decide +kernel
    funext i j; exact this i j
  rw [e]
  exact ⟨BallsTwo.r1, BallsTwo.count_all BallsTwo.r1 BallsTwo.s1, BallsTwo.count_in' BallsTwo.full12 BallsTwo.low8 BallsTwo.r1 BallsTwo.t1⟩

/-- 3,025 moves inside the square and 17,762 moves in all; the center counts too. -/
theorem unequal_classes : Regular unequalClasses 5 ∧ #(ball 1 unequalClasses) = 1 + 17762 ∧ #(inside unequalClasses) = 3025 := by
  have e : unequalClasses = BallsTwo.table BallsTwo.m2 := by
    have : ∀ i j, unequalClasses i j = BallsTwo.table BallsTwo.m2 i j := by decide +kernel
    funext i j; exact this i j
  rw [e]
  exact ⟨BallsTwo.r2, BallsTwo.count_all BallsTwo.r2 BallsTwo.s2, BallsTwo.count_in' BallsTwo.full12 BallsTwo.low8 BallsTwo.r2 BallsTwo.t2⟩

end FiniteMath.Verification.BallsTwoTables
