module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Two basic matrices of size 9 × 16 and real rank five

The two tables of the paper, for a word and for an isolated point as pivot, are compared with the
entries 148 and 149 in the catalogue of maximal basic zero-one matrices of real rank five by
Pullagurla (Zenodo, record 24889045, file `rank5_maximal_basic.json`). The catalogue identifies
matrices that differ by permutations of rows and columns, or by transposition, which cannot occur
between matrices of size 9 × 16. -/

noncomputable section
namespace FiniteMath.Verification.ProductClasses

open Matrix

abbrev Table := Matrix (Fin 9) (Fin 16) ℕ

/-- The digit `t` of a four-bit word. -/
def bit (x : Fin 16) (t : ℕ) : ℕ := x.val / 2^t % 2

/-- The table for a word. With `z = 1` exactly for the zero word the rows are `z`, the four digits
`x₁, …, x₄` and the four sums `xᵢ + z`. -/
def word : Table := fun i x =>
  if i.val = 0 then (if x = 0 then 1 else 0)
  else if i.val ≤ 4 then bit x (i.val - 1)
  else bit x (i.val - 5) + if x = 0 then 1 else 0

/-- The table for an isolated point. The rows are `1`, the four digits and their complements. -/
def isolated : Table := fun i x =>
  if i.val = 0 then 1
  else if i.val ≤ 4 then bit x (i.val - 1)
  else 1 - bit x (i.val - 5)

/-- The catalogue entry with number 148. -/
def class148 : Table :=
  ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    ![0,0,0,1,0,0,0,1,1,1,0,1,1,1,1,0],
    ![0,0,1,0,0,1,1,0,0,1,1,0,1,1,1,0],
    ![0,1,0,0,1,0,1,0,1,0,1,1,0,1,1,0],
    ![1,0,0,0,1,1,0,1,0,0,1,1,1,0,1,0],
    ![0,0,0,1,0,0,0,1,1,1,0,1,1,1,1,1],
    ![0,0,1,0,0,1,1,0,0,1,1,0,1,1,1,1],
    ![0,1,0,0,1,0,1,0,1,0,1,1,0,1,1,1],
    ![1,0,0,0,1,1,0,1,0,0,1,1,1,0,1,1]]

/-- The catalogue entry with number 149. -/
def class149 : Table :=
  ![![0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1],
    ![0,0,0,0,1,1,1,1,0,0,0,0,1,1,1,1],
    ![0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1],
    ![0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1],
    ![1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0],
    ![1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0],
    ![1,1,1,1,0,0,0,0,1,1,1,1,0,0,0,0],
    ![1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0],
    ![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]

/-- Zero-one entries, no zero row or column, and no repeated row or column. -/
structure Basic (M : Table) : Prop where
  binary : ∀ i j, M i j = 0 ∨ M i j = 1
  row_nonzero : ∀ i, ∃ j, M i j ≠ 0
  column_nonzero : ∀ j, ∃ i, M i j ≠ 0
  rows : ∀ i i', (∀ j, M i j = M i' j) → i = i'
  columns : ∀ j j', (∀ i, M i j = M i j') → j = j'

/-- Equality up to permutations of the rows and of the columns. -/
def Equivalent (M N : Table) : Prop :=
  ∃ (r : Equiv.Perm (Fin 9)) (c : Equiv.Perm (Fin 16)), ∀ i j, N i j = M (r i) (c j)

/-- The rank over the reals. -/
def realRank (M : Table) : ℕ := (M.map (Nat.cast : ℕ → ℝ)).rank

/-- The marked cells of the first table. -/
def wordCells (i : Fin 9) (x : Fin 16) : Prop :=
  (i.val = 0 ∧ x.val = 0) ∨ (1 ≤ i.val ∧ i.val ≤ 4 ∧ x.val = 2^(i.val - 1))

/-- The marked cells of the second table. -/
def isolatedCells (i : Fin 9) (x : Fin 16) : Prop :=
  (1 ≤ i.val ∧ i.val ≤ 4 ∧ x.val = 16 - 2^(i.val - 1)) ∨ (5 ≤ i.val ∧ x.val = 2^(i.val - 5) - 1)

end FiniteMath.Verification.ProductClasses
end
