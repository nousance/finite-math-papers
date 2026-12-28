module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # Counting all complete tables

A table without repeated rows or columns is complete if no further distinct row or column can
be adjoined to it at the same rank. The statements bound the number of complete zero-one tables
of rank `d` up to permutations of the rows and of the columns, and the number of complete
tables of signs of rank `d+1` up to permutations and sign changes of the rows and of the
columns. In a table of signs, equal and opposite lines count as repeated. -/

noncomputable section
namespace FiniteMath.Verification.ProductComplete

/-- A table with `a` rows and `b` columns. -/
structure Table where
  a : ℕ
  b : ℕ
  entry : Matrix (Fin a) (Fin b) ℝ

/-- The table with one more row. -/
def addRow {I J : Type} (M : Matrix I J ℝ) (v : J → ℝ) : Matrix (Option I) J ℝ :=
  Matrix.of fun i => i.elim v M

/-- A zero-one table with no repeated rows. Every zero-one row that keeps the rank is present
already. -/
def BinaryRows {I J : Type} [Fintype J] (M : Matrix I J ℝ) : Prop :=
  Function.Injective M.row ∧
    ∀ v : J → ℝ, (∀ j, v j = 0 ∨ v j = 1) → (addRow M v).rank = M.rank → ∃ i, M.row i = v

/-- The complete zero-one tables of rank `d`. -/
def binary (d : ℕ) : Set Table :=
  {T | T.entry.rank = d ∧ (∀ i j, T.entry i j = 0 ∨ T.entry i j = 1) ∧
    BinaryRows T.entry ∧ BinaryRows T.entry.transpose}

/-- A table of signs with no two equal or opposite rows. For every row of signs that keeps the
rank, this row or its negative is present already. -/
def SignRows {I J : Type} [Fintype J] (M : Matrix I J ℝ) : Prop :=
  (∀ i j, M.row i = M.row j ∨ M.row i = -M.row j → i = j) ∧
    ∀ v : J → ℝ, (∀ j, v j = 1 ∨ v j = -1) → (addRow M v).rank = M.rank →
      ∃ i, M.row i = v ∨ M.row i = -v

/-- The complete tables of signs of rank `r`. -/
def signs (r : ℕ) : Set Table :=
  {T | T.entry.rank = r ∧ (∀ i j, T.entry i j = 1 ∨ T.entry i j = -1) ∧
    SignRows T.entry ∧ SignRows T.entry.transpose}

/-- The tables agree up to permutations of the rows and of the columns. -/
def Permuted (S T : Table) : Prop :=
  ∃ (e : Fin S.a ≃ Fin T.a) (f : Fin S.b ≃ Fin T.b), ∀ i j, S.entry i j = T.entry (e i) (f j)

/-- The tables agree up to permutations and sign changes of the rows and of the columns. -/
def SignPermuted (S T : Table) : Prop :=
  ∃ (e : Fin S.a ≃ Fin T.a) (f : Fin S.b ≃ Fin T.b) (r : Fin S.a → ℝ) (c : Fin S.b → ℝ),
    (∀ i, r i = 1 ∨ r i = -1) ∧ (∀ j, c j = 1 ∨ c j = -1) ∧
    ∀ i j, S.entry i j = r i * c j * T.entry (e i) (f j)

/-- The classes of the tables in `S` for the relation `R`. -/
def classes (R : Table → Table → Prop) (S : Set Table) : Set (Set Table) :=
  (fun T => {T' ∈ S | R T T'}) '' S

/-- The number of complete zero-one tables of rank `d`, up to permutations. -/
def binaryCount (d : ℕ) : ℕ := (classes Permuted (binary d)).ncard

/-- The number of complete tables of signs of rank `r`, up to permutations and sign changes. -/
def signCount (r : ℕ) : ℕ := (classes SignPermuted (signs r)).ncard

/-- Both relations are equivalence relations. -/
theorem relations : Equivalence Permuted ∧ Equivalence SignPermuted := by
  sorry

/-- The numbers are finite and satisfy the bound. -/
theorem complete_tables {d p : ℕ} (pos : 1 ≤ d) (hp : p = (d+1).choose 2) :
    (classes Permuted (binary d)).Finite ∧ (classes SignPermuted (signs (d+1))).Finite ∧
    binaryCount d ≤ 2^(d * (d + ⌊(d/2 : ℝ) * Real.logb 2 d⌋₊)) * (p+1)^p ∧
    signCount (d+1) ≤ 2^(d * (d + ⌊(d/2 : ℝ) * Real.logb 2 d⌋₊)) * (p+1)^p := by
  sorry

/-- Both logarithms are at most a constant times `d ^ 2 * log (2 * d)`. -/
theorem logarithms : ∃ C : ℝ, ∀ d : ℕ, 1 ≤ d →
    Real.log (binaryCount d) ≤ C * (d^2 * Real.log (2*d)) ∧
    Real.log (signCount (d+1)) ≤ C * (d^2 * Real.log (2*d)) := by
  sorry

/-- All complete tables of signs of the ranks `1` to `r`, counted twice for the two choices of
the side that is called the rows. -/
theorem all_ranks {r : ℕ} (pos : 1 ≤ r) :
    (∀ j ∈ Finset.Icc 1 r, (classes SignPermuted (signs j)).Finite) ∧
    ∑ j ∈ Finset.Icc 1 r, 2 * signCount j ≤ 2^(4 * r^2 * Nat.clog 2 (2*r)) := by
  sorry

end FiniteMath.Verification.ProductComplete
