module

public import Review.BlocksRemarksProof.Star
public import Review.BlocksRemarksProof.One
public import Review.BlocksRemarksProof.Hidden

@[expose] public section

/-! # Values of the bound F(m, b) -/

noncomputable section
open Finset
namespace ChangingBlocks
namespace Values

theorem bound_two (m : ℕ) : bound m 2 = m.factorial := by simp [bound]

theorem table : bound 3 2 / 2 = 3 ∧ bound 4 2 / 2 = 12 ∧ bound 4 3 / 2 = 2 ∧ bound 5 2 / 2 = 60 ∧
    bound 5 3 / 2 = 6 ∧ bound 5 4 / 2 = 2 ∧ bound 6 3 / 2 = 18 ∧ bound 6 4 / 2 = 4 := by
  simp [bound, prod_range_succ, Nat.factorial]

end Values
end ChangingBlocks
