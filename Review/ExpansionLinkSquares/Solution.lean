module

public import Review.ExpansionLinkProof.SquaresCount

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkSquares

open Finset
open scoped Classical Matrix


/-- The first row and the first column of A consist of ones. Remove them and send 1 to 0 and
−1 to 1. The rank drops by one. -/
theorem remove_border (m n : ℕ) (A : Matrix (Fin (m+1)) (Fin (n+1)) ℝ)
    (hr : ∀ j, A 0 j = 1) (hc : ∀ i, A i 0 = 1) :
    A.rank = (Matrix.of fun (i : Fin m) (j : Fin n) => (1 - A i.succ j.succ)/2).rank + 1 := by
  exact remove A hr hc

#print axioms remove_border

/-- Every matrix of zeros and ones comes from 2^(m+n+1) sign matrices with one more row and
column. -/
theorem border_count (m n r : ℕ) :
    signs (m+1) (n+1) (r+1) = 2^(m+n+1) * bits m n r := by
  exact border m n r

#print axioms border_count

/-- The formulas of the paper are the counts of sign matrices. -/
theorem paper_counts :
    (∀ n, 1 ≤ n → (signs 1 n 1 : ℤ) = Q₁ n) ∧ (∀ n, 2 ≤ n → (signs 2 n 2 : ℤ) = Q₂ n) ∧
    (∀ n, 3 ≤ n → (signs 3 n 3 : ℤ) = Q₃ n) ∧ (∀ n, 4 ≤ n → (signs 4 n 4 : ℤ) = Q₄ n) ∧
    (∀ m n, 3 ≤ m → 3 ≤ n → (signs m n 3 : ℤ) = rankThree m n) ∧
    ∀ m n, 4 ≤ m → 4 ≤ n → (signs m n 4 : ℤ) = rankFour m n := by
  exact ⟨fun _ => full₁, fun _ => full₂, fun _ => full₃, fun _ => full₄, fun _ _ => count_three,
    fun _ _ => count_four⟩

#print axioms paper_counts

/-- The square cases of the two formulas of the paper and the formulas of the OEIS. The square
of order n+1 with signs belongs to the square of order n with zeros and ones. The propositions
of the paper need n ≥ 2 at rank three and n ≥ 3 at rank four. For smaller n all four sides are
zero. -/
theorem formulas_agree (n : ℕ) :
    (rankThree (n+1) (n+1) : ℚ) = 2^(2*n+1) * A401073 n ∧
    (rankFour (n+1) (n+1) : ℚ) = 2^(2*n+1) * A401074 n := by
  exact ⟨three_agree n, four_agree n⟩

#print axioms formulas_agree

/-- A401073 counts the n × n matrices of zeros and ones of real rank two, for every n. The
second and third formulas of the entry agree with the first. -/
theorem rank_two (n : ℕ) :
    (bits n n 2 : ℚ) = A401073 n ∧
    A401073 n = 12^n - 2*8^n - (3/2)*9^n + 3*6^n + 4^n - 3^n - 2^n + 1/2 ∧
    A401073 n = (n+1).stirlingSecond 3 * (2 * n.stirlingSecond 2 * (2 * n.stirlingSecond 2 + 1) +
      6 * (n+1).stirlingSecond 4) := by
  exact ⟨bits_two n, second_formula n, third_formula n⟩

#print axioms rank_two

/-- A401074 counts the n × n matrices of zeros and ones of real rank three, for every n. The
closed form of Jianing Song in the entry agrees with the first formula. -/
theorem rank_three (n : ℕ) :
    (bits n n 3 : ℚ) = A401074 n ∧
    A401074 n = (8*32^n + 30*30^n - 75*25^n - 144*24^n + 300*20^n + 180*18^n - 140*16^n
      - 300*15^n + 96*12^n + 150*10^n - 72*9^n - 112*8^n + 138*6^n - 30*5^n - 8*4^n - 36*3^n
      + 14*2^n + 1)/24 := by
  exact ⟨bits_three n, song_formula n⟩

#print axioms rank_three

/-- All terms printed in the two entries. -/
theorem printed_terms :
    (List.range 21).map (fun n => bits n n 2) = terms73 ∧
    (List.range 18).map (fun n => bits n n 3) = terms74 := by
  exact ⟨list_two, list_three⟩

#print axioms printed_terms

end FiniteMath.Verification.ExpansionLinkSquares
end
