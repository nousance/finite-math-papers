module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The scalar inequality behind the pivot saving -/

namespace FiniteMath.SymmCount

/-- Step 1, for `κ ≥ d`, with the maximum split into its two terms. -/
theorem scalar_step (s d κ δ : ℝ) (hd : 0 ≤ d) (hds : d ≤ s/2) (hdκ : d ≤ κ) (hκs : κ ≤ s - d)
    (hδ : 0 ≤ δ) (hδκ : δ ≤ κ) (hδs : δ ≤ s - κ) :
    d*s/2 ≤ κ*(s-d) + δ*(s-κ-δ-3*d) ∨ d*s/2 ≤ κ*(s-d) + δ*(δ-(s-κ-d)) := by
  by_cases h : d < s/4 ∧ κ ≤ s/2 - d
  · left
    obtain ⟨h1, h2⟩ := h
    have a : 0 ≤ κ*(s-d) - d*s/2 := by nlinarith
    have b : 0 ≤ 2*κ*(s-2*d-κ) - d*s/2 := by nlinarith [mul_nonneg (sub_nonneg.2 hdκ) (sub_nonneg.2 h2)]
    nlinarith [mul_nonneg hδ (sub_nonneg.2 hδκ)]
  · right
    suffices (s-κ-d)^2/4 ≤ κ*(s-d) - d*s/2 by nlinarith [sq_nonneg (δ - (s-κ-d)/2)]
    by_cases h1 : d < s/4
    · have h2 : s/2 - d ≤ κ := by
        by_contra h3; exact h ⟨h1, by linarith⟩
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hκs), mul_nonneg hd (sub_nonneg.2 h1.le)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hdκ) (sub_nonneg.2 hκs), mul_nonneg (sub_nonneg.2 (not_lt.1 h1)) (sub_nonneg.2 hds)]

theorem scalar (s d κ δ e : ℝ) (hd : 0 ≤ d) (hds : d ≤ s/2) (hκ : 0 ≤ κ) (hκs : κ ≤ s - d)
    (hδ : 0 ≤ δ) (hδκ : δ ≤ min κ (s-κ)) (he : 0 ≤ e) (hes : e ≤ min (2*d) (s-κ-δ)) :
    d*s/2 - s * max (d-κ) 0 ≤ κ*(s-d) + δ*(s-κ+d-δ-2*e) := by
  obtain ⟨a1, a2⟩ := le_min_iff.1 hδκ
  obtain ⟨b1, b2⟩ := le_min_iff.1 hes
  have e1 : δ*(s-κ-δ-3*d) ≤ δ*(s-κ+d-δ-2*e) := mul_le_mul_of_nonneg_left (by linarith) hδ
  have e2 : δ*(δ-(s-κ-d)) ≤ δ*(s-κ+d-δ-2*e) := mul_le_mul_of_nonneg_left (by linarith) hδ
  rcases le_total d κ with h | h
  · rw [max_eq_right (by linarith)]
    rcases scalar_step s d κ δ hd hds h hκs hδ a1 a2 with k | k <;> linarith
  · rw [max_eq_left (by linarith)]
    have h3 : 0 ≤ (d-κ)*(κ-δ) := mul_nonneg (by linarith) (by linarith)
    rcases scalar_step s d d δ hd hds le_rfl (by linarith) hδ (by linarith) (by linarith) with k | k
    · nlinarith
    · nlinarith

end FiniteMath.SymmCount
