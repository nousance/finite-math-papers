module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! # Square matrices of ranks two and three with entries zero and one

The counts of sign matrices of ranks three and four are compared with the sequences A401073
and A401074 of the OEIS, which count the n × n matrices with entries 0 and 1 of real rank two
and three. The formulas below are those printed in the two entries, as read on 23 December
2026. Generating functions, recurrences and asymptotic forms of the entries are left out. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkSquares

open Finset
open scoped Classical Matrix

/-- The number of m × n matrices with entries 1 and −1 of real rank r. -/
def signs (m n r : ℕ) : ℕ :=
  (univ.filter fun x : Fin m → Fin n → Bool =>
    (Matrix.of fun i j => if x i j then (1:ℝ) else -1).rank = r).card

/-- The number of m × n matrices with entries 0 and 1 of real rank r. -/
def bits (m n r : ℕ) : ℕ :=
  (univ.filter fun x : Fin m → Fin n → Bool =>
    (Matrix.of fun i j => if x i j then (1:ℝ) else 0).rank = r).card

/-! ## The formulas of the paper -/

/-- The number W_a(t) of signed partitions of t labels into a blocks. -/
def W (a t : ℕ) : ℤ := if a ≤ t then 2^(t-a) * Nat.stirlingSecond t a else 0

/-- The expression of Proposition 3b at rank d, where Q n stands for Q(d,n). -/
def low (d : ℕ) (Q : ℕ → ℤ) (m n : ℕ) : ℤ :=
  W d m * Q n + W d n * Q m - W d m * W d n * Q d

/-- The numbers Q(d,n) for d = 1, …, 4, each computed from the smaller ranks. -/
def Q₁ (n : ℕ) : ℤ := 2^n
def Q₂ (n : ℕ) : ℤ := 2^(2*n) - low 1 Q₁ 2 n
def Q₃ (n : ℕ) : ℤ := 2^(3*n) - (low 1 Q₁ 3 n + low 2 Q₂ 3 n)
def Q₄ (n : ℕ) : ℤ := 2^(4*n) - (low 1 Q₁ 4 n + low 2 Q₂ 4 n + low 3 Q₃ 4 n)

/-- The count of Proposition 3b at rank three. -/
def rankThree (m n : ℕ) : ℤ := low 3 Q₃ m n

/-- The count of Proposition 3c at rank four, with its correction. -/
def rankFour (m n : ℕ) : ℤ :=
  low 4 Q₄ m n + 921600 * (W 5 m * W 5 n + 2 * W 5 m * W 6 n + 2 * W 6 m * W 5 n)

/-! ## The formulas of the OEIS -/

/-- A401073, first formula. -/
def A401073 (n : ℕ) : ℚ := (3^n - 2^(n+1) + 1) * (2*4^n - 3*3^n + 1) / 2

/-- A401073, the first terms, from n = 0 on. -/
def terms73 : List ℕ := [0, 0, 6, 288, 6750, 118800, 1807806, 25316928, 336954750, 4340689200,
  54722091006, 679849318368, 8361563778750, 102120142597200, 1241042538972606,
  15029227746580608, 181550246239914750, 2189142531592498800, 26362467279122580606,
  317167319770896879648, 3813228620821020018750]

def N₁ (n : ℕ) : ℚ := (8^n - 12*6^n + 30*5^n - 35*4^n + 24*3^n - 10*2^n + 2)/6
def F₁ (n : ℕ) : ℚ := 4^n - 3*3^n + 3*2^n - 1
def N₂ (n : ℕ) : ℚ := (6^n - 5*5^n + 10*4^n - 10*3^n + 5*2^n - 1)/8
def F₂ (n : ℕ) : ℚ := 5^n - 6*3^n + 8*2^n - 3
def N₃ (n : ℕ) : ℚ := 4 * N₂ n
def F₃ (n : ℕ) : ℚ := 5^n - 4^n - 3*3^n + 5*2^n - 2
def N₄ (n : ℕ) : ℚ := 5*(5^n - 4*4^n + 6*3^n - 4*2^n + 1)/8
def F₄ (n : ℕ) : ℚ := 6^n - 2*4^n - 4*3^n + 9*2^n - 4
def N₅ (n : ℕ) : ℚ := (4^n - 3*3^n + 3*2^n - 1)/6
def F₅ (n : ℕ) : ℚ := 8^n - 6*4^n - 3*3^n + 17*2^n - 9

/-- A401074, first formula, with the ten sequences above. -/
def A401074 (n : ℕ) : ℚ := N₁ n * F₁ n + N₂ n * F₂ n + N₃ n * F₃ n + N₄ n * F₄ n + N₅ n * F₅ n

/-- A401074, the first terms, from n = 0 on. -/
def terms74 : List ℕ := [0, 0, 0, 174, 36000, 3159750, 190071000, 9271660734, 397046059200,
  15591544803750, 576420549111000, 20407041419804094, 699875046062992800,
  23441378134160463750, 771283547351649423000, 25037652148677223408254,
  804514141369507173076800, 25651243447132741971507750]

/-! ## The comparison -/

/-- The first row and the first column of A consist of ones. Remove them and send 1 to 0 and
−1 to 1. The rank drops by one. -/
theorem remove_border (m n : ℕ) (A : Matrix (Fin (m+1)) (Fin (n+1)) ℝ)
    (hr : ∀ j, A 0 j = 1) (hc : ∀ i, A i 0 = 1) :
    A.rank = (Matrix.of fun (i : Fin m) (j : Fin n) => (1 - A i.succ j.succ)/2).rank + 1 := by
  sorry

/-- Every matrix of zeros and ones comes from 2^(m+n+1) sign matrices with one more row and
column. -/
theorem border_count (m n r : ℕ) :
    signs (m+1) (n+1) (r+1) = 2^(m+n+1) * bits m n r := by
  sorry

/-- The formulas of the paper are the counts of sign matrices. -/
theorem paper_counts :
    (∀ n, 1 ≤ n → (signs 1 n 1 : ℤ) = Q₁ n) ∧ (∀ n, 2 ≤ n → (signs 2 n 2 : ℤ) = Q₂ n) ∧
    (∀ n, 3 ≤ n → (signs 3 n 3 : ℤ) = Q₃ n) ∧ (∀ n, 4 ≤ n → (signs 4 n 4 : ℤ) = Q₄ n) ∧
    (∀ m n, 3 ≤ m → 3 ≤ n → (signs m n 3 : ℤ) = rankThree m n) ∧
    ∀ m n, 4 ≤ m → 4 ≤ n → (signs m n 4 : ℤ) = rankFour m n := by
  sorry

/-- The square cases of the two formulas of the paper and the formulas of the OEIS. The square
of order n+1 with signs belongs to the square of order n with zeros and ones. The propositions
of the paper need n ≥ 2 at rank three and n ≥ 3 at rank four. For smaller n all four sides are
zero. -/
theorem formulas_agree (n : ℕ) :
    (rankThree (n+1) (n+1) : ℚ) = 2^(2*n+1) * A401073 n ∧
    (rankFour (n+1) (n+1) : ℚ) = 2^(2*n+1) * A401074 n := by
  sorry

/-- A401073 counts the n × n matrices of zeros and ones of real rank two, for every n. The
second and third formulas of the entry agree with the first. -/
theorem rank_two (n : ℕ) :
    (bits n n 2 : ℚ) = A401073 n ∧
    A401073 n = 12^n - 2*8^n - (3/2)*9^n + 3*6^n + 4^n - 3^n - 2^n + 1/2 ∧
    A401073 n = (n+1).stirlingSecond 3 * (2 * n.stirlingSecond 2 * (2 * n.stirlingSecond 2 + 1) +
      6 * (n+1).stirlingSecond 4) := by
  sorry

/-- A401074 counts the n × n matrices of zeros and ones of real rank three, for every n. The
closed form of Jianing Song in the entry agrees with the first formula. -/
theorem rank_three (n : ℕ) :
    (bits n n 3 : ℚ) = A401074 n ∧
    A401074 n = (8*32^n + 30*30^n - 75*25^n - 144*24^n + 300*20^n + 180*18^n - 140*16^n
      - 300*15^n + 96*12^n + 150*10^n - 72*9^n - 112*8^n + 138*6^n - 30*5^n - 8*4^n - 36*3^n
      + 14*2^n + 1)/24 := by
  sorry

/-- All terms printed in the two entries. -/
theorem printed_terms :
    (List.range 21).map (fun n => bits n n 2) = terms73 ∧
    (List.range 18).map (fun n => bits n n 3) = terms74 := by
  sorry

end FiniteMath.Verification.ExpansionLinkSquares
end
