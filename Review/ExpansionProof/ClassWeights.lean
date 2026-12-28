module

public import Review.ExpansionProof.ClassRows

@[expose] public section

/-! # Evaluation of the ordered size sum on a fixed label set -/

noncomputable section
namespace FiniteMath.Boundary.Classes

open Finset
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem sum_contribution (s : ℕ) (g : ℝ → ℝ) :
    ∑ r ∈ records, contribution s g r = Expansion.Sixth.classWeight s g := by
  norm_num [records,contribution,multiplicity,Nat.choose,Expansion.Sixth.classWeight]
  split_ifs <;> first | omega | ring

end FiniteMath.Boundary.Classes
end
