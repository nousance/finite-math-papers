module

public import Review.ExpansionLinkProof.RankBridge

@[expose] public section

/-! # Values of the full-row counts up to six columns -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkRank

open Finset

private theorem one (n : ℕ) (hn : 1 ≤ n) : ranked 1 n 1 = 2^n := by
  simpa using full_split 1 n le_rfl hn

private theorem two (n : ℕ) (hn : 2 ≤ n) : ranked 2 n 2 + ranked 2 n 1 = 2^(2*n) := by
  simpa [sum_Ico_succ_top] using full_split 2 n (by decide) hn

private theorem three (n : ℕ) (hn : 3 ≤ n) :
    ranked 3 n 3 + (ranked 3 n 1 + ranked 3 n 2) = 2^(3*n) := by
  simpa [sum_Ico_succ_top] using full_split 3 n (by decide) hn

private theorem four (n : ℕ) (hn : 4 ≤ n) :
    ranked 4 n 4 + (ranked 4 n 1 + ranked 4 n 2 + ranked 4 n 3) = 2^(4*n) := by
  simpa [sum_Ico_succ_top] using full_split 4 n (by decide) hn

theorem b (m a v : ℕ) (h : (if a ≤ m then 2^(m-a) * Nat.stirlingSecond m a else 0) = v) :
    blocks m a = v := h

theorem q2 : ranked 2 2 2 = 8 ∧ ranked 2 3 2 = 48 ∧ ranked 2 4 2 = 224 ∧ ranked 2 5 2 = 960 ∧
    ranked 2 6 2 = 3968 := by
  have h (n : ℕ) (hn : 2 ≤ n) := low_total 2 n 1 (by decide) (by omega) (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  rw [b 2 1 2 (by decide)] at h2 h3 h4 h5 h6
  rw [b 3 1 4 (by decide)] at h3
  rw [b 4 1 8 (by decide)] at h4
  rw [b 5 1 16 (by decide)] at h5
  rw [b 6 1 32 (by decide)] at h6
  have e1 := one 1 (by decide)
  have e2 := one 2 (by decide)
  have e3 := one 3 (by decide)
  have e4 := one 4 (by decide)
  have e5 := one 5 (by decide)
  have e6 := one 6 (by decide)
  have t2 := two 2 (by decide)
  have t3 := two 3 (by decide)
  have t4 := two 4 (by decide)
  have t5 := two 5 (by decide)
  have t6 := two 6 (by decide)
  norm_num at e1 e2 e3 e4 e5 e6 t2 t3 t4 t5 t6
  rw [e1, e2] at h2 h3 h4 h5 h6
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h5
  rw [e6] at h6
  omega

end FiniteMath.Verification.ExpansionLinkRank
end
