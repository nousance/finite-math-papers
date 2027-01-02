module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # What low rank looks like

The number of sign matrices of a small rank `r`. A type identifies a row, or a column, with its
negative. Apart from the matrices with only `r` row types or only `r` column types, two families
account for almost all matrices of rank `r`. All counts are divided by `2 ^ (m + n)`. -/

noncomputable section
namespace FiniteMath.Verification.CorankLow

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def bits (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 0 ∨ A i j = 1}

def signs (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 1 ∨ A i j = -1}

variable {m n : ℕ}

/-- The number of rows up to sign. -/
def rowTypes (A : Mat m n) : ℕ := (Set.range fun i => ({A.row i, -A.row i} : Set (Fin n → ℝ))).ncard

/-- The number of columns up to sign. -/
def colTypes (A : Mat m n) : ℕ := rowTypes A.transpose

/-- The number of sign matrices with the property `E`, divided by `2 ^ (m + n)`. -/
def count (m n : ℕ) (E : Mat m n → Prop) : ℝ := ({A ∈ signs m n | E A}.ncard : ℝ) / 2 ^ (m + n)

/-- The probability of `E` for a matrix of independent fair bits. -/
def bitProb (m n : ℕ) (E : Mat m n → Prop) : ℝ :=
  ({A ∈ bits m n | E A}.ncard : ℝ) / (bits m n).ncard

/-- `2 ^ (r - 1)`. With `U = U r` the text writes `B = U / 2` and `D = 3 * U / 4`. -/
def U (r : ℕ) : ℝ := 2 ^ (r - 1)

/-- Copies: `x` rows of `r` types and `y` columns. -/
def F (r x y : ℕ) : ℝ := 1 / 2 ^ r * Nat.stirlingSecond x r * U r ^ y

/-- Opposite pairs: `2 * (r - 1)` row types. -/
def J (r x y : ℕ) : ℝ :=
  ((2 * (r - 1)).factorial * Nat.stirlingSecond x (2 * (r - 1)) : ℝ) / (2 ^ r * (r - 1).factorial) *
    ((U r / 2 + 1) ^ y - (U r / 2) ^ y)

/-- Four rows: `r + 1` row types, of which four satisfy a relation. -/
def H (r x y : ℕ) : ℝ :=
  (8 * (r + 1).choose 4 * Nat.stirlingSecond x (r + 1) : ℝ) / 2 ^ (r + 1) * (3 * U r / 4) ^ y

/-- Both orientations of the copies. -/
def copies (r m n : ℕ) : ℝ := F r m n + F r n m

/-- Both orientations of the other two families. -/
def rest (r m n : ℕ) : ℝ := (J r m n + J r n m) + (H r m n + H r n m)

/-- The relative error. -/
def δ (r m : ℕ) : ℝ := Real.exp (-(m / (32 * r) : ℝ))

/-- The counts at rank `r`. `Nat.clog 2 (2 * r)` is the logarithm of `2 * r` rounded up. -/
theorem second_count {r m n : ℕ} (hr : 16 ≤ r) (hmn : m ≤ n)
    (hm : 512 * r ^ 2 * Nat.clog 2 (2 * r) ≤ m) :
    |count m n (fun A => A.rank = r ∧ r < rowTypes A ∧ r < colTypes A) - rest r m n| ≤
      δ r m * rest r m n ∧
    |count m n (fun A => A.rank = r) - (copies r m n + rest r m n)| ≤ δ r m * rest r m n ∧
    |count m n (fun A => A.rank ≤ r) - (copies r m n + rest r m n)| ≤ δ r m * rest r m n ∧
    rest r m n ≤ Real.exp (-(m / (4 * r) : ℝ)) * copies r m n := by
  sorry

/-- Fair bits with one row and one column fewer, at rank `r - 1`. -/
theorem fair_bits {r m n : ℕ} (hr : 16 ≤ r) (hmn : m ≤ n)
    (hm : 512 * r ^ 2 * Nat.clog 2 (2 * r) ≤ m) :
    let c : ℝ := 2 ^ (m + n) / 2 ^ (m * n)
    |bitProb (m - 1) (n - 1) (fun A => A.rank = r - 1) - c * (copies r m n + rest r m n)| ≤
      c * (δ r m * rest r m n) ∧
    |bitProb (m - 1) (n - 1) (fun A => A.rank ≤ r - 1) - c * (copies r m n + rest r m n)| ≤
      c * (δ r m * rest r m n) := by
  sorry

end FiniteMath.Verification.CorankLow
