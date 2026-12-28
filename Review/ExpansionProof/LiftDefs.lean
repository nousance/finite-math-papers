module

public import Review.ExpansionProof.CorrectionDefs
public import Review.ExpansionProof.CoreHalf

@[expose] public section

/-! # The reduced cores at half the maximal sign count -/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Lift

open Module Finset Core
open scoped Classical

variable {s r : ℕ} {V : Space s}

/-- Fully active, copy-free systems of defect `r` on `s` fixed labels.
The finite pool uses the sign grid for closure. -/
def cores (s r : ℕ) : Finset (Space s) :=
  (Correction.spanned s r).filter Reduced

theorem mem_cores :
    V ∈ cores s r ↔ Reduced V ∧ finrank ℝ V + r = s ∧ signSpan V = V ∧
      2 * (accepted V).card = 2 ^ finrank ℝ V := by
  rw [cores, mem_filter, Correction.mem_spanned_half]
  tauto

end FiniteMath.Boundary.Expansion.Lift
end
