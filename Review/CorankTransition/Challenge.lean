module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! # The change with shape

Among the sign matrices of rank `r` with more than `r` row types and more than `r` column types,
almost all consist of opposite pairs or satisfy a relation between four rows, or their transposes
do. The statements give the share of each family, compare the two orientations, and find the
aspect ratio at which one family overtakes the other. A type identifies a row, or a column, with
its negative. All counts are divided by `2 ^ (m + n)`. -/

noncomputable section
namespace FiniteMath.Verification.CorankTransition

open Filter
open scoped Topology

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def signs (m n : ℕ) : Set (Mat m n) := {A | ∀ i j, A i j = 1 ∨ A i j = -1}

variable {m n : ℕ}

/-- The number of rows up to sign. -/
def rowTypes (A : Mat m n) : ℕ := (Set.range fun i => ({A.row i, -A.row i} : Set (Fin n → ℝ))).ncard

/-- The number of columns up to sign. -/
def colTypes (A : Mat m n) : ℕ := rowTypes A.transpose

/-- The number of sign matrices with the property `E`, divided by `2 ^ (m + n)`. -/
def count (m n : ℕ) (E : Mat m n → Prop) : ℝ := ({A ∈ signs m n | E A}.ncard : ℝ) / 2 ^ (m + n)

/-- `2 ^ (r - 1)`. With `U = U r` the text writes `B = U / 2` and `D = 3 * U / 4`. -/
def U (r : ℕ) : ℝ := 2 ^ (r - 1)

/-- Opposite pairs: `2 * (r - 1)` row types. -/
def J (r x y : ℕ) : ℝ :=
  ((2 * (r - 1)).factorial * Nat.stirlingSecond x (2 * (r - 1)) : ℝ) / (2 ^ r * (r - 1).factorial) *
    ((U r / 2 + 1) ^ y - (U r / 2) ^ y)

/-- Four rows: `r + 1` row types, of which four satisfy a relation. -/
def H (r x y : ℕ) : ℝ :=
  (8 * (r + 1).choose 4 * Nat.stirlingSecond x (r + 1) : ℝ) / 2 ^ (r + 1) * (3 * U r / 4) ^ y

/-- Both orientations of the other two families. -/
def rest (r m n : ℕ) : ℝ := (J r m n + J r n m) + (H r m n + H r n m)

/-- The relative error. -/
def δ (r m : ℕ) : ℝ := Real.exp (-(m / (32 * r) : ℝ))

/-- The range of the count. `Nat.clog 2 (2 * r)` is the logarithm of `2 * r` rounded up. -/
def Range (r m n : ℕ) : Prop := 16 ≤ r ∧ m ≤ n ∧ 512 * r ^ 2 * Nat.clog 2 (2 * r) ≤ m

/-- The probability of `E` given rank `r` and more than `r` types on each side. -/
def given (r m n : ℕ) (E : Mat m n → Prop) : ℝ :=
  count m n (fun A => (A.rank = r ∧ r < rowTypes A ∧ r < colTypes A) ∧ E A) /
    count m n (fun A => A.rank = r ∧ r < rowTypes A ∧ r < colTypes A)

/-- The numbers of row and column types of the two families have the shares of the families. -/
theorem shares {r m n : ℕ} (h : Range r m n) :
    let ε := 2 * δ r m / (1 - δ r m)
    |given r m n (fun A => rowTypes A = 2 * (r - 1)) - J r m n / rest r m n| ≤ ε ∧
    |given r m n (fun A => colTypes A = 2 * (r - 1)) - J r n m / rest r m n| ≤ ε ∧
    |given r m n (fun A => rowTypes A = r + 1) - H r m n / rest r m n| ≤ ε ∧
    |given r m n (fun A => colTypes A = r + 1) - H r n m / rest r m n| ≤ ε := by
  sorry

/-- The chance that `x` independent uniform draws reach all of `j` boxes. -/
theorem occupancy (x : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    1 - j * Real.exp (-(x / j : ℝ)) ≤ (j.factorial * Nat.stirlingSecond x j : ℝ) / j ^ x ∧
    (j.factorial * Nat.stirlingSecond x j : ℝ) / j ^ x ≤ 1 := by
  sorry

/-- The smaller set of types belongs to the shorter side. -/
theorem orientation {r m n : ℕ} (h : Range r m n) :
    J r n m / J r m n ≤ 2 * (2 * (r - 1) / (U r / 2 + 1)) ^ (n - m) ∧
    H r n m / H r m n ≤ 2 * ((r + 1) / (3 * U r / 4)) ^ (n - m) := by
  sorry

/-- The exponential rate of the ratio of the two families as the rank grows and `(n - m) / m`
converges. -/
theorem rate {r m n : ℕ → ℕ} {t : ℝ} (h : ∀ i, Range (r i) (m i) (n i)) (hr : Tendsto r atTop atTop)
    (ht : Tendsto (fun i => ((n i - m i : ℕ) : ℝ) / m i) atTop (𝓝 t)) :
    Tendsto (fun i => 1 / (m i : ℝ) * Real.log (J (r i) (m i) (n i) / H (r i) (m i) (n i))) atTop
      (𝓝 (Real.log (4 / 3) - t * Real.log (3 / 2))) := by
  sorry

/-- Opposite pairs predominate below the limiting aspect ratio and four rows above it, both
orientations included. -/
theorem transition {r m n : ℕ → ℕ} {s : ℝ} (h : ∀ i, Range (r i) (m i) (n i))
    (hr : Tendsto r atTop atTop) (hs : Tendsto (fun i => (n i : ℝ) / m i) atTop (𝓝 s)) :
    let P := fun i => J (r i) (m i) (n i) + J (r i) (n i) (m i)
    let Q := fun i => H (r i) (m i) (n i) + H (r i) (n i) (m i)
    (s < 1 + Real.log (4 / 3) / Real.log (3 / 2) → Tendsto (fun i => P i / Q i) atTop atTop) ∧
    (1 + Real.log (4 / 3) / Real.log (3 / 2) < s → Tendsto (fun i => Q i / P i) atTop atTop) := by
  sorry

theorem critical_ratio :
    |1 + Real.log (4 / 3) / Real.log (3 / 2) - 1.7095| ≤ 0.00005 := by
  sorry

/-- The effect of one more column at a fixed rank. -/
theorem one_column {r m n : ℕ} (hr : 3 ≤ r) (hm : 2 * (r - 1) ≤ m) (hn : 1 ≤ n) :
    let factor := (H r m (n + 1) / J r m (n + 1)) / (H r m n / J r m n)
    3 * U r / 4 / (U r / 2 + 1) * (n / (n + 1)) ≤ factor ∧
      factor ≤ 3 * U r / 4 / (U r / 2 + 1) := by
  sorry

end FiniteMath.Verification.CorankTransition
