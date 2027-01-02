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
public import Review.BallsAlgorithmProof.Index
public import Review.BallsAlgorithmProof.Work

@[expose] public section

/-! # Counting a ball exactly

Companion to Paper 8, Rank distance in regular binary matrices, the theorem on counting a ball
exactly. X is any binary table with m rows and n columns, and k is the least positive integer for
which no k by k submatrix of X is constant. The program below counts the tables with the margins of
X at each exact rank of the difference, with any prescribed entries, and converts between such
tables and their lexicographic indices. The number of cases and table entries is at most a power of
m + n with exponent proportional to k. The cost of a single step in bit operations is not modeled. -/

noncomputable section
namespace FiniteMath.Verification.BallsAlgorithm
open Finset
open scoped Classical

abbrev Table (m n : ℕ) := Fin m → Fin n → Bool

variable {m n a b : ℕ}

/-- The difference Y - X. -/
def difference (Y X : Table m n) : Matrix (Fin m) (Fin n) ℚ :=
  fun i j => (if Y i j then 1 else 0) - if X i j then 1 else 0

/-- The same number of ones on every line. -/
def SameMargins (Y X : Table m n) : Prop :=
  (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧ ∀ j, #{i | Y i j = true} = #{i | X i j = true}

/-- Prescribed output entries; none means that the entry is free. -/
abbrev Prescription (m n : ℕ) := Fin m → Fin n → Option Bool

def Agrees (q : Prescription m n) (Y : Table m n) : Prop := ∀ i j b, q i j = some b → Y i j = b

/-- The tables Y with the margins of X, rank of Y - X equal to rho and the prescribed entries. -/
def sphere (X : Table m n) (ρ : ℕ) (q : Prescription m n) : Finset (Table m n) :=
  univ.filter fun Y => SameMargins Y X ∧ (difference Y X).rank = ρ ∧ Agrees q Y

/-- X has a constant submatrix with u rows and u columns. -/
def Constant (u : ℕ) (X : Table m n) : Prop :=
  ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (b : Bool), #I = u ∧ #J = u ∧ ∀ i ∈ I, ∀ j ∈ J, X i j = b

/-- The least positive k for which no k by k submatrix is constant. -/
def least (X : Table m n) : ℕ := sInf {k | 1 ≤ k ∧ ¬ Constant k X}

/-! ## The program -/

/-- The entry x may be changed by w: the result is a bit y that agrees with the prescription. -/
def Fits (x : Bool) (w : SignType) (o : Option Bool) : Prop :=
  ∃ y : Bool, ((if y then 1 else 0 : ℚ) = (if x then 1 else 0) + (w : ℚ)) ∧ ∀ b, o = some b → y = b

variable {a b : ℕ}

/-- A case with a kinds of rows and b kinds of columns: a ternary pattern, the number of lines of
each type, and the places of the lines whose type is small. -/
abbrev Case (m n a b : ℕ) := (Fin a → Fin b → SignType) × (Fin a → Fin (m + 1)) × (Fin b → Fin (n + 1)) ×
  (Fin m → Option (Fin a)) × (Fin n → Option (Fin b))

abbrev Case.pattern (c : Case m n a b) : Fin a → Fin b → SignType := c.1
abbrev Case.rowSize (c : Case m n a b) : Fin a → Fin (m + 1) := c.2.1
abbrev Case.colSize (c : Case m n a b) : Fin b → Fin (n + 1) := c.2.2.1
abbrev Case.rowPlace (c : Case m n a b) : Fin m → Option (Fin a) := c.2.2.2.1
abbrev Case.colPlace (c : Case m n a b) : Fin n → Option (Fin b) := c.2.2.2.2

/-- The cases that the program runs through: fewer than k lines are placed in each type. -/
def listed (m n a b k : ℕ) : Finset (Case m n a b) :=
  univ.filter fun c => (∀ s, #{i | c.rowPlace i = some s} < k) ∧ ∀ t, #{j | c.colPlace j = some t} < k

/-- The checks in one case, for the rank rho, the prescription q and the bound k. A type is small if
it has fewer than k lines. -/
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

/-- The types that row i can take: its place if it has one, otherwise the large types that are
compatible with the placed columns. -/
def rowChoices (X : Table m n) (q : Prescription m n) (k : ℕ) (c : Case m n a b) (i : Fin m) : Finset (Fin a) :=
  univ.filter fun s => c.rowPlace i = some s ∨ c.rowPlace i = none ∧ k ≤ (c.rowSize s : ℕ) ∧
    ∀ j t, c.colPlace j = some t → Fits (X i j) (c.pattern s t) (q i j)

/-- The same for column j. -/
def colChoices (X : Table m n) (q : Prescription m n) (k : ℕ) (c : Case m n a b) (j : Fin n) : Finset (Fin b) :=
  univ.filter fun t => c.colPlace j = some t ∨ c.colPlace j = none ∧ k ≤ (c.colSize t : ℕ) ∧
    ∀ i s, c.rowPlace i = some s → Fits (X i j) (c.pattern s t) (q i j)

/-- The number of ways to give the first l lines types from the lists A so that type s is used u s
times. The lines are processed in order and the table entries are indexed by l and u. -/
def ways : (l : ℕ) → (Fin l → Finset (Fin a)) → (Fin a → ℕ) → ℕ
  | 0, _, u => if u = 0 then 1 else 0
  | l + 1, A, u => ∑ s ∈ A (Fin.last l), if 0 < u s then ways l (fun i => A i.castSucc) (Function.update u s (u s - 1)) else 0

/-- The two independent counts in one case. -/
def caseCount (X : Table m n) (q : Prescription m n) (k : ℕ) (c : Case m n a b) : ℕ :=
  ways m (rowChoices X q k c) (fun s => c.rowSize s) * ways n (colChoices X q k c) (fun t => c.colSize t)

/-- The program: for each pair a, b the sum over all cases is divided by a! b!. -/
def count (X : Table m n) (ρ : ℕ) (q : Prescription m n) : ℕ :=
  ∑ a ∈ range (3 ^ ρ + 1), ∑ b ∈ range (3 ^ ρ + 1),
    (∑ c ∈ listed m n a b (least X) with Passes X ρ q (least X) c, caseCount X q (least X) c) / (a.factorial * b.factorial)

/-- The prescription q with the entry at the cell c fixed to be v. -/
def fix (q : Prescription m n) (c : Fin m × Fin n) (v : Bool) : Prescription m n :=
  fun i j => if i = c.1 ∧ j = c.2 then some v else q i j

/-- All cells, row by row. -/
def cells (m n : ℕ) : List (Fin m × Fin n) := List.finRange m ×ˢ List.finRange n

/-- From a table to its index: at each free cell with a one, add the number of completions that have
a zero there. The list holds the cells still to be read. -/
def index (X : Table m n) (ρ : ℕ) : List (Fin m × Fin n) → Prescription m n → Table m n → ℕ
  | [], _, _ => 0
  | c :: L, q, Y =>
    if q c.1 c.2 = none then
      if Y c.1 c.2 = true then count X ρ (fix q c false) + index X ρ L (fix q c true) Y else index X ρ L (fix q c false) Y
    else index X ρ L q Y

/-- From an index to the table: at each free cell count the completions that have a zero there. -/
def tableAt (X : Table m n) (ρ : ℕ) : List (Fin m × Fin n) → Prescription m n → ℕ → Table m n
  | [], q, _ => fun i j => (q i j).getD false
  | c :: L, q, t =>
    if q c.1 c.2 = none then
      if t < count X ρ (fix q c false) then tableAt X ρ L (fix q c false) t
      else tableAt X ρ L (fix q c true) (t - count X ρ (fix q c false))
    else tableAt X ρ L q t

/-- Cells in reading order. -/
def Earlier (c c' : Fin m × Fin n) : Prop := c.1 < c'.1 ∨ c.1 = c'.1 ∧ c.2 < c'.2

/-- The lexicographic order of tables. -/
def Less (Z Y : Table m n) : Prop :=
  ∃ c : Fin m × Fin n, Z c.1 c.2 = false ∧ Y c.1 c.2 = true ∧ ∀ c', Earlier c' c → Z c'.1 c'.2 = Y c'.1 c'.2

/-! ## The size of the computation -/

/-- One case costs one unit for the checks and one for each entry (i, u) of the two tables, where i
lines are used and u is at most the vector of sizes. -/
def caseWork (c : Case m n a b) : ℕ :=
  1 + (m + 1) * ∏ s, ((c.rowSize s : ℕ) + 1) + (n + 1) * ∏ t, ((c.colSize t : ℕ) + 1)

/-- The number of units spent on all cases by `count X ρ q`. -/
def work (X : Table m n) (ρ : ℕ) : ℕ :=
  ∑ a ∈ range (3 ^ ρ + 1), ∑ b ∈ range (3 ^ ρ + 1), ∑ c ∈ listed m n a b (least X), caseWork c

/-- The tables with row sums r and column sums c. -/
def tables (r : Fin m → ℕ) (c : Fin n → ℕ) : Finset (Table m n) :=
  univ.filter fun X => (∀ i, #{j | X i j = true} = r i) ∧ ∀ j, #{i | X i j = true} = c j

/-- The mean of F for a uniform table with the given margins. -/
def mean (r : Fin m → ℕ) (c : Fin n → ℕ) (F : Table m n → ℝ) : ℝ := (∑ X ∈ tables r c, F X) / #(tables r c)

/-! The definitions repeated here agree with those of the proof modules. -/

lemma passes_iff {X : Table m n} {ρ : ℕ} {q : Prescription m n} {k : ℕ} {c : Case m n a b} :
    Passes X ρ q k c ↔ BallsAlg.Passes X ρ q k c :=
  ⟨fun h => ⟨h.rows_distinct, h.cols_distinct, h.rank, h.row_pos, h.col_pos, h.row_total, h.col_total, h.row_sum, h.col_sum, h.row_placed, h.col_placed, h.small_small, h.large_zero, h.large_large⟩,
    fun h => ⟨h.rows_distinct, h.cols_distinct, h.rank, h.row_pos, h.col_pos, h.row_total, h.col_total, h.row_sum, h.col_sum, h.row_placed, h.col_placed, h.small_small, h.large_zero, h.large_large⟩⟩

lemma ways_same : ∀ (l : ℕ) (A : Fin l → Finset (Fin a)) (u : Fin a → ℕ), ways l A u = BallsAlg.ways l A u
  | 0, _, _ => rfl
  | l + 1, A, u => by unfold ways BallsAlg.ways; simp only [ways_same l]

lemma sum_same (X : Table m n) (ρ : ℕ) (q : Prescription m n) (a b k : ℕ) :
    ∑ c ∈ listed m n a b k with Passes X ρ q k c, caseCount X q k c =
      ∑ c ∈ BallsAlg.listed m n a b k with BallsAlg.Passes X ρ q k c, BallsAlg.caseCount X q k c := by
  refine sum_congr (filter_congr fun c _ => passes_iff) fun c _ => ?_
  unfold caseCount BallsAlg.caseCount
  rw [ways_same, ways_same]; rfl

lemma count_same (X : Table m n) (ρ : ℕ) (q : Prescription m n) : count X ρ q = BallsAlg.count X ρ q := by
  unfold count BallsAlg.count
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_same]; rfl

lemma index_same (X : Table m n) (ρ : ℕ) (Y : Table m n) : ∀ (L : List (Fin m × Fin n)) (q : Prescription m n),
    index X ρ L q Y = BallsAlg.index X ρ L q Y
  | [], _ => rfl
  | c :: L, q => by unfold index BallsAlg.index; simp only [index_same X ρ Y L, count_same]; rfl

lemma table_same (X : Table m n) (ρ : ℕ) : ∀ (L : List (Fin m × Fin n)) (q : Prescription m n) (t : ℕ),
    tableAt X ρ L q t = BallsAlg.tableAt X ρ L q t
  | [], _, _ => rfl
  | c :: L, q, t => by unfold tableAt BallsAlg.tableAt; simp only [table_same X ρ L, count_same]; rfl

/-- The number k exists. -/
theorem least_spec (X : Table m n) : 1 ≤ least X ∧ ¬ Constant (least X) X := BallsAlg.least_spec X

/-- The program counts the tables of exact rank rho with the margins of X and the prescribed entries. -/
theorem count_correct (X : Table m n) (ρ : ℕ) (q : Prescription m n) : count X ρ q = #(sphere X ρ q) := (count_same X ρ q).trans (BallsAlg.count_eq X ρ q)

/-- The division by a! b! leaves no remainder, for each pair a, b. -/
theorem division_exact (X : Table m n) (ρ : ℕ) (q : Prescription m n) (a b : ℕ) :
    a.factorial * b.factorial ∣ ∑ c ∈ listed m n a b (least X) with Passes X ρ q (least X) c, caseCount X q (least X) c := by rw [sum_same]; exact BallsAlg.divides X ρ q a b

/-- The index of a table is the number of tables before it in lexicographic order. -/
theorem index_correct {X : Table m n} {ρ : ℕ} {q : Prescription m n} {Y : Table m n} (hY : Y ∈ sphere X ρ q) :
    index X ρ (cells m n) q Y = #{Z ∈ sphere X ρ q | Less Z Y} := (index_same X ρ Y _ q).trans (BallsAlg.index_eq hY)

/-- Reading the table back from its index. -/
theorem table_of_index {X : Table m n} {ρ : ℕ} {q : Prescription m n} {Y : Table m n} (hY : Y ∈ sphere X ρ q) :
    tableAt X ρ (cells m n) q (index X ρ (cells m n) q Y) = Y := by rw [index_same, table_same]; exact BallsAlg.tableAt_index hY

/-- Every number below the count is the index of the table that the program returns for it. -/
theorem index_of_table {X : Table m n} {ρ : ℕ} {q : Prescription m n} {t : ℕ} (ht : t < count X ρ q) :
    tableAt X ρ (cells m n) q t ∈ sphere X ρ q ∧ index X ρ (cells m n) q (tableAt X ρ (cells m n) q t) = t := by rw [table_same, index_same]; exact BallsAlg.index_tableAt (by rw [count_same, BallsAlg.count_eq] at ht; exact ht)

/-- Each conversion runs once through the m n cells, with at most one call of `count` at each. -/
theorem conversion_calls (m n : ℕ) : (cells m n).length = m * n := BallsAlg.cells_length m n

/-- The number of cases and table entries is at most N^(C k) for N = m + n, where C depends on rho only. -/
theorem work_bound (hm : 1 ≤ m) (hn : 1 ≤ n) (X : Table m n) (ρ : ℕ) :
    work X ρ ≤ (m + n) ^ ((2 * 9 ^ ρ + 7 * 3 ^ ρ + 3) * least X) := BallsAlg.work_le hm hn X ρ

/-- The numbers have polynomial length: every table entry is at most a^l, and the total for each pair
a, b, before the division, is at most a! b! 2^(m n). -/
theorem numbers_small (X : Table m n) (ρ : ℕ) (q : Prescription m n) (a b : ℕ) :
    (∀ (l : ℕ) (A : Fin l → Finset (Fin a)) (u : Fin a → ℕ), ways l A u ≤ a ^ l) ∧
      ∑ c ∈ listed m n a b (least X) with Passes X ρ q (least X) c, caseCount X q (least X) c ≤
        a.factorial * b.factorial * 2 ^ (m * n) := ⟨fun l A u => (ways_same l A u).trans_le (BallsAlg.ways_le l A u), (sum_same X ρ q a b _).trans_le (BallsAlg.case_sum_le X ρ q a b)⟩

/-- Every fixed moment s of the number of cases and table entries is at most exp(K log^2 N), for a
uniform table with given feasible margins whose row sums differ by at most C log N and whose column
sums are between eta m and (1 - eta) m, or the same with rows and columns exchanged. -/
theorem work_moments (ρ : ℕ) {η : ℝ} (hη : 0 < η) (C : ℝ) {s : ℝ} (hs : 0 ≤ s) : ∃ K : ℝ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    ∀ (r : Fin m → ℕ) (c : Fin n → ℕ), (tables r c).Nonempty →
      ((∀ i j, (r i : ℝ) ≤ r j + C * Real.log (m + n)) ∧ (∀ j, η * m ≤ c j ∧ (c j : ℝ) ≤ (1 - η) * m) ∨
        (∀ i j, (c i : ℝ) ≤ c j + C * Real.log (m + n)) ∧ (∀ i, η * n ≤ r i ∧ (r i : ℝ) ≤ (1 - η) * n)) →
        mean r c (fun X => (work X ρ : ℝ) ^ s) ≤ Real.exp (K * Real.log (m + n) ^ 2) := BallsAlg.moments ρ hη C hs

end FiniteMath.Verification.BallsAlgorithm
