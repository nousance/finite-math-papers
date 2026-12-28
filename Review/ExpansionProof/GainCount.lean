module

public import Review.ExpansionProof.GainMarks
public import Review.ExpansionProof.MarkedDefs

@[expose] public section

/-! # Marked directions per signed copy system in the transition polynomial -/

noncomputable section
namespace FiniteMath.Boundary.Core.SignedCopy

open Finset Expansion
open scoped Classical

variable {m k : ℕ} (C : SignedCopy m k)

private theorem diagonal_factor (l : ℕ) : 2 ^ (l-1) - 2 = 2 * (2 ^ (l-2) - 1) := by
  match l with
  | 0 | 1 => decide
  | n + 2 => simp [pow_succ', Nat.mul_sub]

theorem splitCount_diagonal (j : Fin k) :
    C.size j * C.splitCount j j = 2 * (C.size j * (2^(C.size j - 2) - 1)) := by
  simp only [splitCount, ite_true, diagonal_factor]
  ring

theorem splitCount_off_diagonal (j : Fin k) :
    C.size j * (∑ b ∈ univ.erase j, C.splitCount j b) =
      2 * (if C.size j = 2 then ∑ b ∈ univ.erase j, (2 ^ C.size b - 2) else 0) := by
  by_cases hs : C.size j = 2
  · rw [ite_eq_left hs, hs]
    refine congrArg (fun n => 2 * n) (sum_congr rfl ?_)
    exact fun b hb => by simp [splitCount, (mem_erase.mp hb).1, hs]
  · rw [ite_eq_right hs, mul_zero, sum_eq_zero, mul_zero]
    exact fun b hb => by simp [splitCount, (mem_erase.mp hb).1, hs]

/-- The first term chooses the middle label of one block and an unordered
nontrivial split of the rest. The second chooses a marked pair and a
different block with an oriented nontrivial split. The orientation of the
pair removes simultaneous reversal. -/
theorem card_maximal :
    (C.extra.filter (fun V => gain V = 2)).card = Marked.directions C.size := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [C.twice_card_maximal, C.count_by_block, Marked.directions, mul_add, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_sum_erase _ _ (mem_univ j), mul_add, C.splitCount_diagonal,
    C.splitCount_off_diagonal]

end FiniteMath.Boundary.Core.SignedCopy
end
