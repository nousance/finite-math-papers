module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.RankFour

open Filter Finset Topology
open scoped Classical

/-! # Exact type counts at every positive rank and the first exceptions -/

open scoped Matrix

abbrev Board (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {m n : ℕ}

def board (x : Fin m → Fin n → Bool) : Board m n :=
  Matrix.of fun i j => if x i j then 1 else -1

/-- The least row equal to row i up to a global sign. -/
def firstRow (A : Board m n) (i : Fin m) : Fin m :=
  let cls := univ.filter fun j => A.row i = A.row j ∨ A.row i = -A.row j
  cls.min' ⟨i, by simp [cls]⟩

def types (A : Board m n) : ℕ := (univ.image (firstRow A)).card

def blocks (m a : ℕ) : ℕ := 2^(m-a) * Nat.stirlingSecond m a

def count (m n d : ℕ) (E : Board m n → Prop) : ℕ :=
  ((univ : Finset (Fin m → Fin n → Bool)).filter fun x =>
    (board x).rank = d ∧ E (board x)).card

def sector (m n d a b : ℕ) : ℕ :=
  count m n d fun A => types A = a ∧ types Aᵀ = b

def outside (m n d : ℕ) : ℕ :=
  count m n d fun A => d < types A ∧ d < types Aᵀ

def fullCount (d n : ℕ) : ℕ := count d n d (fun _ => True)

def fourth (m n : ℕ) : ℕ :=
  921600 * (blocks m 5 * blocks n 5 +
    2 * blocks m 5 * blocks n 6 + 2 * blocks m 6 * blocks n 5)

/-- Each compressed board has the same number of labelled realizations. -/
theorem compression (m n d a b : ℕ) (hd : 0 < d) :
    sector m n d a b = blocks m a * blocks n b * sector a b d a b := by
  sorry

/-- Sum over type counts to recover the total at any positive rank. -/
theorem all_types (m n d : ℕ) (hd : 0 < d) :
    count m n d (fun _ => True) =
      ∑ a ∈ range (m+1), ∑ b ∈ range (n+1),
        blocks m a * blocks n b * sector a b d a b := by
  sorry

/-- The first exception to coverage by a signed partition on one side
has one of exactly three reduced shapes. -/
theorem shapes (m n : ℕ) (x : Fin m → Fin n → Bool) (hr : (board x).rank = 4)
    (ha : 4 < types (board x)) (hb : 4 < types (board x)ᵀ) :
    (types (board x) = 5 ∧ types (board x)ᵀ = 5) ∨
    (types (board x) = 5 ∧ types (board x)ᵀ = 6) ∨
    (types (board x) = 6 ∧ types (board x)ᵀ = 5) := by
  sorry

/-- There are forty signed four-term equations and six projective
column types per equation. The falling factorial is zero for b > 6. -/
theorem five_rows (b : ℕ) (hb : 5 ≤ b) :
    sector 5 b 4 5 b = 40 * (2^b * Nat.descFactorial 6 b) := by
  sorry

/-- Exact number with more types than the rank on both sides. -/
theorem missed (m n : ℕ) : outside m n 4 = fourth m n := by
  sorry

/-- Full rank-four formula, with overlap moved to the left. -/
theorem rank_four (m n : ℕ) (hm : 4 ≤ m) (hn : 4 ≤ n) :
    count m n 4 (fun _ => True) + blocks m 4 * blocks n 4 * fullCount 4 4 =
      blocks m 4 * fullCount 4 n + blocks n 4 * fullCount 4 m + fourth m n := by
  sorry

/-- Counts of the first exceptions for three small rectangles. -/
theorem examples :
    outside 5 5 4 = 921600 ∧ outside 5 6 4 = 29491200 ∧ outside 6 6 4 = 940032000 := by
  sorry

end FiniteMath.Boundary.Verification.RankFour
end
