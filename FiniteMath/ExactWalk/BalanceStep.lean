module

public import FiniteMath.ExactWalk.BalanceScore
public import FiniteMath.ExactWalk.Volume

@[expose] public section

/-!
# A strict increase from a single unbalanced coordinate

Doubling an exposed column with a small diagonal projection entry, or
halving one with a large entry, increases the product of the two selected
principal minors by a factor greater than 16/9.
-/

noncomputable section
namespace LazyWalk.Exact
open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {t : ℕ}
  {C : Matrix (Fin t) J ℝ} {u v : Fin t ↪ J} {j : J}

private theorem scalar_gain {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    (hbad : ¬ (1 / 6 ≤ x ∧ x ≤ 5 / 6)) :
    ∃ c : ℝ, 0 < c ∧ 16 / 9 * (1 + (c^2 - 1) * x)^2 < c^2 := by
  rcases lt_or_ge x (1 / 6) with h | h
  · refine ⟨2, by norm_num, ?_⟩
    have hu : (1 + 3 * x)^2 < (3/2 : ℝ)^2 := by
      nlinarith [hx.1]
    linarith
  · have h' : 5/6 < x := lt_of_not_ge fun he => hbad ⟨h, he⟩
    refine ⟨1/2, by norm_num, ?_⟩
    have hu : (1 - 3/4 * x)^2 < (3/8 : ℝ)^2 := by
      nlinarith [hx.2]
    linarith

theorem balanceScore_stretch (hu : goodBasis C u) (hj : j ∈ exposed u v)
    {c : ℝ} (hc : 0 < c) :
    balanceScore (C * diagonal (stretch j c)) u v *
      (1 + (c^2 - 1) * rowProj C j j)^2 = balanceScore C u v * c^2 := by
  have hnew := gram_det_ne_zero _ (goodBasis_scaled hu (stretch_pos j hc))
  rw [gram_update C hu j c] at hnew
  have hfactor := right_ne_zero_of_mul hnew
  have hgram := gram_det_ne_zero C hu
  unfold balanceScore
  rw [det_stretch_pair C hj, gram_update C hu j c]
  field_simp

theorem balanceScore_gain (hu : goodBasis C u) (hv : goodBasis C v)
    (hj : j ∈ exposed u v)
    (hbad : ¬ (1/6 ≤ rowProj C j j ∧ rowProj C j j ≤ 5/6)) :
    ∃ c : ℝ, 0 < c ∧ 16 / 9 * balanceScore C u v <
      balanceScore (C * diagonal (stretch j c)) u v := by
  obtain ⟨c, hc, hgain⟩ := scalar_gain
    (projector_diag_bounds (rowProj_symmetric C) (rowProj_idempotent C hu) j) hbad
  refine ⟨c, hc, ?_⟩
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (1 + (c^2 - 1) * rowProj C j j))
  rw [balanceScore_stretch hu hj hc, mul_comm (16 / 9 : ℝ), mul_assoc]
  exact mul_lt_mul_of_pos_left hgain (balanceScore_pos hu hv)

end LazyWalk.Exact
