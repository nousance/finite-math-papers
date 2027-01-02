module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Exact counts of sign arrays of small rank

Every array of signs `±1` is counted once and the rank is over the reals. A witness is a space
of allowed columns of codimension `k` that contains `2^(m-k)` sign vectors, the largest number
possible, and contains every column of the array. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkRank

open Filter Finset Module Topology
open scoped Classical Matrix

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)
abbrev Board (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {m n : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

def board (x : Fin m → Fin n → Bool) : Board m n := Matrix.of fun i j => if x i j then 1 else -1

def Maximal (k : ℕ) (V : Space m) : Prop :=
  finrank ℝ V + k = m ∧ (univ.filter fun y : Fin m → Bool => signs y ∈ V).card = 2^(m-k)

def Fits (V : Space m) (A : Board m n) : Prop := ∀ j, (fun i => A i j) ∈ V

/-- Some maximal space of codimension `k` explains the rows of `A`. -/
def Witness (k : ℕ) (A : Board m n) : Prop := ∃ V : Space m, Maximal k V ∧ Fits V A

/-- The arrays of rank `d` with the property `E`. -/
def count (m n d : ℕ) (E : Board m n → Prop) : ℕ :=
  (univ.filter fun x : Fin m → Fin n → Bool => (board x).rank = d ∧ E (board x)).card

def ranked (m n d : ℕ) : ℕ := count m n d fun _ => True

/-- Signed partitions of `m` labels into `a` blocks. -/
def blocks (m a : ℕ) : ℕ := if a ≤ m then 2^(m-a) * Nat.stirlingSecond m a else 0

/-- Two rows agree up to a global sign. -/
def Same (A : Board m n) (i j : Fin m) : Prop := A i = A j ∨ A i = -A j

/-- The number of distinct rows up to sign: count each class at its least label. -/
def types (A : Board m n) : ℕ := (univ.filter fun i => ∀ j < i, ¬ Same A i j).card

/-- Arrays of rank `d` with exactly `a` row types and `b` column types. -/
def sector (m n d a b : ℕ) : ℕ := count m n d fun A => types A = a ∧ types Aᵀ = b

/-- Exactly one of the two sides has a witness at deficiency two. -/
def OneSide (A : Board m m) : Prop := (Witness 2 A ∧ ¬ Witness 2 Aᵀ) ∨ (Witness 2 Aᵀ ∧ ¬ Witness 2 A)

def Both (A : Board m m) : Prop := Witness 2 A ∧ Witness 2 Aᵀ

def Neither (A : Board m m) : Prop := ¬ Witness 2 A ∧ ¬ Witness 2 Aᵀ

/-- The spaces of three equal or opposite labels, all others free. -/
def Triple (V : Space m) : Prop := Maximal 2 V ∧ (univ.filter fun i => Pi.single i (1:ℝ) ∉ V).card = 3

/-- The spaces of two disjoint pairs of equal or opposite labels, all others free. -/
def TwoPairs (V : Space m) : Prop := Maximal 2 V ∧ (univ.filter fun i => Pi.single i (1:ℝ) ∉ V).card = 4

/-- Occurrences on both sides, summed over all arrays. -/
def occurrences (P : Space m → Prop) : ℕ :=
  ∑ x : Fin m → Fin m → Bool,
    ({V | P V ∧ Fits V (board x)}.ncard + {V | P V ∧ Fits V (board x)ᵀ}.ncard)

/-- The five-by-five array of the paper. -/
def five : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 1, 1, -1, -1; 1, -1, -1, 1, 1; -1, 1, -1, 1, -1; -1, -1, 1, -1, 1; 1, 1, 1, 1, 1]

/-- For `d ≤ 4` rows and `n ≥ d` columns, the full-row count follows from the counts of smaller
rank, and each count of rank `s < d` in this shape follows from full-row counts. -/
theorem full_rows (d n : ℕ) (h1 : 1 ≤ d) (h4 : d ≤ 4) (hn : d ≤ n) :
    ranked d n d + ∑ s ∈ Ico 1 d, ranked d n s = 2^(d*n) ∧
      ∀ s ∈ Ico 1 d, ranked d n s + blocks d s * blocks n s * ranked s s s =
        blocks d s * ranked s n s + blocks n s * ranked s d s := by
  sorry

theorem full_values : ranked 1 1 1 = 2 ∧ ranked 2 2 2 = 8 ∧ ranked 3 3 3 = 192 ∧
    ranked 4 4 4 = 22272 := by
  sorry

/-- The table of arrays with exact deficiency two. -/
theorem finite_table :
    (ranked 4 4 2 = 6272 ∧ count 4 4 2 OneSide = 0 ∧ count 4 4 2 Both = 6272 ∧
      count 4 4 2 Neither = 0) ∧
    (ranked 5 5 3 = 3456000 ∧ count 5 5 3 OneSide = 1536000 ∧ count 5 5 3 Both = 1920000 ∧
      count 5 5 3 Neither = 0) ∧
    (ranked 6 6 4 = 6471168000 ∧ count 6 6 4 OneSide = 4025548800 ∧ count 6 6 4 Both = 1505587200 ∧
      count 6 6 4 Neither = 940032000) := by
  sorry

/-- The chances of a unique side. For `5 × 5` each of the `100 + 100` possible witnesses then has
probability `1/200`. -/
theorem unique_side :
    (count 5 5 3 OneSide : ℝ) / ranked 5 5 3 = 4/9 ∧
    (count 6 6 4 OneSide : ℝ) / ranked 6 6 4 = 13104/21065 ∧
    {V : Space 5 | Maximal 2 V}.ncard = 100 ∧
    ∀ V : Space 5, Maximal 2 V →
      (count 5 5 3 (fun A => Fits V A ∧ ¬ Witness 2 Aᵀ) : ℝ) / count 5 5 3 OneSide = 1/200 ∧
      (count 5 5 3 (fun A => Fits V Aᵀ ∧ ¬ Witness 2 A) : ℝ) / count 5 5 3 OneSide = 1/200 := by
  sorry

/-- Four by four: `6400` of the `65536` arrays have deficiency at least two, all of them have a
witness on each side, and the witnesses are counted by `8192` triples and `6144` pairs of pairs. -/
theorem four_by_four :
    Fintype.card (Fin 4 → Fin 4 → Bool) = 65536 ∧
    (univ.filter fun x : Fin 4 → Fin 4 → Bool => (board x).rank + 2 ≤ 4).card = 6400 ∧
    (∀ x : Fin 4 → Fin 4 → Bool, (board x).rank + 2 ≤ 4 →
      Witness 2 (board x) ∧ Witness 2 (board x)ᵀ) ∧
    occurrences (m := 4) Triple = 8192 ∧ occurrences (m := 4) TwoPairs = 6144 := by
  sorry

/-- At ranks one and two both sides have a witness at their own deficiencies. At rank three at
least one side has. -/
theorem witnesses_below_four (m n d : ℕ) (hd : 1 ≤ d) (x : Fin m → Fin n → Bool)
    (hr : (board x).rank = d) :
    (d ≤ 2 → Witness (m-d) (board x) ∧ Witness (n-d) (board x)ᵀ) ∧
    (d ≤ 3 → Witness (m-d) (board x) ∨ Witness (n-d) (board x)ᵀ) := by
  sorry

/-- The array of the paper has rank four, by the row relation and one minor. No two of its rows
and no two of its columns agree up to sign, so neither side has a witness. -/
theorem five_example :
    (∃ x, five = board x) ∧ five 0 + five 1 + five 2 + five 3 = 0 ∧
    (five.submatrix ![0,1,2,4] ![0,1,2,3]).det = 8 ∧ five.rank = 4 ∧
    (∀ i j, i ≠ j → ¬ Same five i j ∧ ¬ Same fiveᵀ i j) ∧
    ¬ Witness 1 five ∧ ¬ Witness 1 fiveᵀ := by
  sorry

/-- Repeating a row and a column keeps rank four and five types on each side at size six, and
again neither side has a witness. -/
theorem six_example :
    let A : Board 6 6 := five.submatrix ![0,1,2,3,4,0] ![0,1,2,3,4,0]
    A.rank = 4 ∧ types A = 5 ∧ types Aᵀ = 5 ∧ Neither A := by
  sorry

/-- The three reduced shapes at rank four and the correction at size six. -/
theorem reduced_counts :
    sector 5 5 4 5 5 = 921600 ∧ sector 5 6 4 5 6 = 1843200 ∧ sector 6 5 4 6 5 = 1843200 ∧
    blocks 6 5 = 30 ∧ blocks 6 6 = 1 ∧
    921600 * (blocks 6 5 * blocks 6 5 + 2 * blocks 6 5 * blocks 6 6 + 2 * blocks 6 6 * blocks 6 5) =
      940032000 := by
  sorry

/-- The maps onto `a` blocks miss at most the fraction `a (1-1/a)^t`, and so the number of signed
partitions is asymptotic to `(2a)^t / (2^a a!)`. -/
theorem blocks_growth (a : ℕ) (ha : 1 ≤ a) :
    (∀ t, 1 - (a.factorial * Nat.stirlingSecond t a : ℝ) / a^t ≤ a * (1 - 1/a)^t) ∧
    Tendsto (fun t : ℕ => (blocks t a : ℝ) / ((2*a)^t / (2^a * a.factorial))) atTop (𝓝 1) := by
  sorry

/-- A fixed sector grows like `(2a)^m (2b)^n`, for independent `m` and `n`. On squares a nonempty
sector has exponential base `4ab`. -/
theorem sector_growth (d a b : ℕ) (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Tendsto (fun z : ℕ × ℕ => (sector z.1 z.2 d a b : ℝ) / ((2*a)^z.1 * (2*b)^z.2))
      (atTop ×ˢ atTop) (𝓝 (sector a b d a b / (2^a * a.factorial * (2^b * b.factorial)))) ∧
    (0 < sector a b d a b →
      Tendsto (fun n : ℕ => (sector n n d a b : ℝ)^(1/(n:ℝ))) atTop (𝓝 (4*a*b))) := by
  sorry

end FiniteMath.Verification.ExpansionLinkRank
end
