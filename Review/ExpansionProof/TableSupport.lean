module

public import Review.ExpansionProof.Support

@[expose] public section

/-! # The initial support bound for the corank-two table -/

noncomputable section
namespace FiniteMath.Boundary.Classes

open Module Expansion

private theorem quarter_lengths : ell 2 ≤ 8 := by
  have h : ∀ s : Fin (4^2),
      2^s.val ≤ s.val.choose (s.val/2) * 2^2 → s.val ≤ 8 := by decide +kernel
  exact h ⟨ell 2, ell_lt_four_pow 2⟩ (le_mu_iff.mp (ell_isGreatest (by decide : 1 ≤ 2)).1.2)

/-- At mass at least one eighth each normalized pivot equation has length
at most eight. The union of the two supports covers every active index. -/
theorem active_le_sixteen {m : ℕ} {V : Core.Space m}
    (hd : m - finrank ℝ V = 2) (hf : 1/8 ≤ fair V) :
    (active V).card ≤ 16 := by
  have h := active_card_le (h := 3) (V := V) (by norm_num; exact hf)
  rw [hd] at h
  exact h.trans (Nat.mul_le_mul_left 2 quarter_lengths)

end FiniteMath.Boundary.Classes
end
