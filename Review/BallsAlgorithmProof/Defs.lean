module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! The program that counts a ball in rank distance. -/

noncomputable section
namespace BallsAlg
open Finset
open scoped Classical

abbrev Table (m n : ℕ) := Fin m → Fin n → Bool

variable {m n : ℕ}

def difference (Y X : Table m n) : Matrix (Fin m) (Fin n) ℚ :=
  fun i j => (if Y i j then 1 else 0) - if X i j then 1 else 0

def SameMargins (Y X : Table m n) : Prop :=
  (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧ ∀ j, #{i | Y i j = true} = #{i | X i j = true}

abbrev Prescription (m n : ℕ) := Fin m → Fin n → Option Bool

def Agrees (q : Prescription m n) (Y : Table m n) : Prop := ∀ i j b, q i j = some b → Y i j = b

def sphere (X : Table m n) (ρ : ℕ) (q : Prescription m n) : Finset (Table m n) :=
  univ.filter fun Y => SameMargins Y X ∧ (difference Y X).rank = ρ ∧ Agrees q Y

def Constant (u : ℕ) (X : Table m n) : Prop :=
  ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (b : Bool), #I = u ∧ #J = u ∧ ∀ i ∈ I, ∀ j ∈ J, X i j = b

def least (X : Table m n) : ℕ := sInf {k | 1 ≤ k ∧ ¬ Constant k X}

/-- The entry x may be changed by w: the result is a bit that agrees with the prescription. -/
def Fits (x : Bool) (w : SignType) (o : Option Bool) : Prop :=
  ∃ y : Bool, ((if y then 1 else 0 : ℚ) = (if x then 1 else 0) + (w : ℚ)) ∧ ∀ b, o = some b → y = b

variable {a b : ℕ}

abbrev Case (m n a b : ℕ) := (Fin a → Fin b → SignType) × (Fin a → Fin (m + 1)) × (Fin b → Fin (n + 1)) ×
  (Fin m → Option (Fin a)) × (Fin n → Option (Fin b))

abbrev Case.pattern (c : Case m n a b) : Fin a → Fin b → SignType := c.1
abbrev Case.rowSize (c : Case m n a b) : Fin a → Fin (m + 1) := c.2.1
abbrev Case.colSize (c : Case m n a b) : Fin b → Fin (n + 1) := c.2.2.1
abbrev Case.rowPlace (c : Case m n a b) : Fin m → Option (Fin a) := c.2.2.2.1
abbrev Case.colPlace (c : Case m n a b) : Fin n → Option (Fin b) := c.2.2.2.2

/-- The cases the program runs through: fewer than k lines are placed in each type. -/
def listed (m n a b k : ℕ) : Finset (Case m n a b) :=
  univ.filter fun c => (∀ s, #{i | c.rowPlace i = some s} < k) ∧ ∀ t, #{j | c.colPlace j = some t} < k

structure Passes (X : Table m n) (ρ : ℕ) (q : Prescription m n) (k : ℕ) (c : Case m n a b) : Prop where
  rows_distinct : ∀ s s', (∀ t, c.pattern s t = c.pattern s' t) → s = s'
  cols_distinct : ∀ t t', (∀ s, c.pattern s t = c.pattern s t') → t = t'
  rank : (Matrix.of fun s t => (c.pattern s t : ℚ)).rank = ρ
  row_pos : ∀ s, 0 < (c.rowSize s : ℕ)
  col_pos : ∀ t, 0 < (c.colSize t : ℕ)
  row_total : ∑ s, (c.rowSize s : ℕ) = m
  col_total : ∑ t, (c.colSize t : ℕ) = n
  row_sum : ∀ s, ∑ t, ((c.colSize t : ℕ) : ℚ) * (c.pattern s t : ℚ) = 0
  col_sum : ∀ t, ∑ s, ((c.rowSize s : ℕ) : ℚ) * (c.pattern s t : ℚ) = 0
  row_placed : ∀ s, #{i | c.rowPlace i = some s} = if (c.rowSize s : ℕ) < k then (c.rowSize s : ℕ) else 0
  col_placed : ∀ t, #{j | c.colPlace j = some t} = if (c.colSize t : ℕ) < k then (c.colSize t : ℕ) else 0
  small_small : ∀ i j s t, c.rowPlace i = some s → c.colPlace j = some t → Fits (X i j) (c.pattern s t) (q i j)
  large_zero : ∀ s t, k ≤ (c.rowSize s : ℕ) → k ≤ (c.colSize t : ℕ) → c.pattern s t = 0
  large_large : ∀ i j, c.rowPlace i = none → c.colPlace j = none → ∀ b, q i j = some b → X i j = b

/-- The types row i can take. -/
def rowChoices (X : Table m n) (q : Prescription m n) (k : ℕ) (c : Case m n a b) (i : Fin m) : Finset (Fin a) :=
  univ.filter fun s => c.rowPlace i = some s ∨ c.rowPlace i = none ∧ k ≤ (c.rowSize s : ℕ) ∧
    ∀ j t, c.colPlace j = some t → Fits (X i j) (c.pattern s t) (q i j)

def colChoices (X : Table m n) (q : Prescription m n) (k : ℕ) (c : Case m n a b) (j : Fin n) : Finset (Fin b) :=
  univ.filter fun t => c.colPlace j = some t ∨ c.colPlace j = none ∧ k ≤ (c.colSize t : ℕ) ∧
    ∀ i s, c.rowPlace i = some s → Fits (X i j) (c.pattern s t) (q i j)

/-- Lines are processed in order, keeping the number of ways to reach each vector of used capacities. -/
def ways : (l : ℕ) → (Fin l → Finset (Fin a)) → (Fin a → ℕ) → ℕ
  | 0, _, u => if u = 0 then 1 else 0
  | l + 1, A, u => ∑ s ∈ A (Fin.last l), if 0 < u s then ways l (fun i => A i.castSucc) (Function.update u s (u s - 1)) else 0

def caseCount (X : Table m n) (q : Prescription m n) (k : ℕ) (c : Case m n a b) : ℕ :=
  ways m (rowChoices X q k c) (fun s => c.rowSize s) * ways n (colChoices X q k c) (fun t => c.colSize t)

def count (X : Table m n) (ρ : ℕ) (q : Prescription m n) : ℕ :=
  ∑ a ∈ range (3 ^ ρ + 1), ∑ b ∈ range (3 ^ ρ + 1),
    (∑ c ∈ listed m n a b (least X) with Passes X ρ q (least X) c, caseCount X q (least X) c) / (a.factorial * b.factorial)

end BallsAlg
