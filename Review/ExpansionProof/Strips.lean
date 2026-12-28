module

public import Review.ExpansionProof.StripsCross

@[expose] public section

/-! # A strict exponential gap for simultaneous opposite occurrences

Allow a factor of 4/3 over each fair pivot bound. The product still costs
less than twice the product of the fair bounds, leaving room to omit a
bounded number of column tests.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Filter Module
open scoped Classical

namespace Strips

private def cap (a : ℕ) : ℝ := 4 / 3 * (1 / 2) ^ a

private theorem cap_pos (a : ℕ) : 0 < cap a := by unfold cap; positivity

private theorem cap_le_one {a : ℕ} (ha : 0 < a) : cap a ≤ 1 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (show 1 ≤ a from ha)
  unfold cap
  rw [pow_one] at h
  linarith only [h]

private theorem fair_lt_cap {t a : ℕ} (V : Core.Space (t+a)) (hV : finrank ℝ V ≤ t) :
    fair V < cap a := by
  have hcount : ((Core.accepted V).card : ℝ) ≤ (2 : ℝ) ^ t := by
    exact_mod_cast (Core.card_le V).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hV)
  calc
    _ ≤ (2 : ℝ) ^ t / 2 ^ (t+a) := div_le_div_of_nonneg_right hcount (by positivity)
    _ = (1 / 2 : ℝ) ^ a := by
      rw [pow_add, ← div_div, div_self (by positivity), one_div_pow]
    _ < _ := lt_mul_of_one_lt_left (by positivity) (by norm_num : (1 : ℝ) < 4 / 3)

private theorem caps_lt {a b : ℕ} (ha : 0 < a) :
    cap a * cap b < (1 / 2 : ℝ) ^ (a+b-1) := by
  have he : (1 / 2 : ℝ) ^ (a+b) = (1 / 2 : ℝ) ^ (a+b-1) * (1 / 2) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  calc
    _ = (16 / 9 : ℝ) * (1 / 2 : ℝ) ^ (a+b) := by unfold cap; rw [pow_add]; ring
    _ < 2 * (1 / 2 : ℝ) ^ (a+b) :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = _ := by rw [he]; ring

end Strips

open Strips

/-- The same law and the same support cap may be used on both sides.
The bound is uniform over both allowed spaces and all the indicated laws. -/
theorem opposite_gap (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (S : ℕ) :
    ∃ γ η : ℝ, 0 < γ ∧ γ < (1 / 2 : ℝ) ^ (a+b-1) ∧ 0 < η ∧
      ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ η → |δ| ≤ η →
        ∀ (V : Core.Space (t+a)) (U : Core.Space (t+b)),
          (active V).card ≤ S → (active U).card ≤ S →
          finrank ℝ V ≤ t → finrank ℝ U ≤ t →
          prob ρ (pos ρ δ) (neg ρ δ) (fun x => occurs V x ∧ occurs U (transpose x)) ≤
            γ ^ t := by
  obtain ⟨_, η₁, _, hc₁, hη₁, hgap₁⟩ := actual_gap (cap a) (cap_pos a) S
  obtain ⟨_, η₂, _, hc₂, hη₂, hgap₂⟩ := actual_gap (cap b) (cap_pos b) S
  obtain ⟨γ, hγ, hγB⟩ := exists_between (caps_lt (b := b) ha)
  have hu := mul_pos (cap_pos a) (cap_pos b)
  refine ⟨γ, min (1/2) (min η₁ η₂), hu.trans hγ, hγB, by positivity, ?_⟩
  filter_upwards [pow_sub_eventually hu hγ S] with t ht
  intro ρ δ hρ hρη hδ V U hVS hUS hV hU
  rw [le_min_iff, le_min_iff] at hρη hδ
  have hρ₁ : ρ ≤ 1 := hρη.1.trans (by norm_num)
  have hp := pos_nonneg hρ₁ hδ.1
  have hn := neg_nonneg hρ₁ hδ.1
  have h₁ : actual ρ (pos ρ δ) (neg ρ δ) V ≤ cap a :=
    (hgap₁ V hVS (fair_lt_cap V hV) ρ δ hρ hρη.2.1 hδ.2.1).trans hc₁.le
  have h₂ : actual ρ (pos ρ δ) (neg ρ δ) U ≤ cap b :=
    (hgap₂ U hUS (fair_lt_cap U hU) ρ δ hρ hρη.2.2 hδ.2.2).trans hc₂.le
  refine (opposite_le hρ hp hn (pos_neg_sum ρ δ) V U).trans (le_trans ?_ ht)
  rw [mul_pow]
  refine mul_le_mul ?_ ?_ (pow_nonneg (mass_nonneg hρ hp hn U) _) (pow_nonneg (cap_pos a).le _)
  · exact (pow_le_pow_left₀ (mass_nonneg hρ hp hn V) h₁ _).trans
      (pow_le_pow_of_le_one (cap_pos a).le (cap_le_one ha) (by omega))
  · exact (pow_le_pow_left₀ (mass_nonneg hρ hp hn U) h₂ _).trans
      (pow_le_pow_of_le_one (cap_pos b).le (cap_le_one hb) (by omega))

end FiniteMath.Boundary.Expansion
end
