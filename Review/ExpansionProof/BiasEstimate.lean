module

public import Review.ExpansionProof.BiasMonomial
public import Review.ExpansionProof.BiasParity
public import Review.ExpansionProof.PlaceSupport

@[expose] public section

/-!
# A uniform remainder for every allowed space with bounded active support

There are at most 2^S choices for each of the two sets of corrected labels,
and each coefficient is bounded by 2^S. Restriction to the active coordinates
bounds the reciprocal of every positive fair mass by a further factor 2^S.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion

open Finset Core
open scoped Classical

variable {m S : ℕ} {V : Space m} {ρ δ : ℝ}

theorem one_le_pow_mul_fair (hs : (active V).card ≤ S) (hf : 0 < fair V) :
    1 ≤ (2 : ℝ)^S * fair V := by
  let U := Place.shrink (I := active V) rfl V
  have he : fair U = fair V := Place.fair_shrink rfl V (Subset.refl _)
  have hn : (accepted U).card ≠ 0 := by
    intro h
    rw [← he, fair, h, Nat.cast_zero, zero_div] at hf
    exact (lt_irrefl _ hf)
  calc
    _ ≤ ((accepted U).card : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    _ = (2 : ℝ)^(active V).card * fair V := by
      rw [← he, fair]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hf.le

namespace Bias

def bound (S : ℕ) : ℝ := ((2 : ℝ)^S)^4

theorem one_le_bound (S : ℕ) : 1 ≤ bound S :=
  one_le_pow₀ (one_le_pow₀ (by norm_num))

theorem bound_pos (S : ℕ) : 0 < bound S := zero_lt_one.trans_le (one_le_bound S)

private theorem powerset_bound {A : Finset (Fin m)} (hs : A.card ≤ S)
    {f : Finset (Fin m) → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ D ∈ A.powerset, |f D| ≤ B) :
    |∑ D ∈ A.powerset, f D| ≤ 2^S * B := by
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ B h)).trans ?_
  rw [nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hB

theorem sum_bound (hs : (active V).card ≤ S)
    (F : Finset (Fin m) → Finset (Fin m) → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ Z D, Even D.card → |F Z D| ≤ E) :
    |∑ Z ∈ (active V).powerset, ∑ D ∈ (active V \ Z).powerset,
        F Z D * coeff V Z D| ≤ ((2 : ℝ)^S)^3 * E := by
  rw [pow_succ, sq, mul_assoc, mul_assoc]
  refine powerset_bound hs (by positivity) fun Z hz => ?_
  refine powerset_bound ((card_le_card sdiff_subset).trans hs) (by positivity) fun D hd => ?_
  have hd' := mem_powerset.mp hd
  by_cases he : Even D.card
  · rw [abs_mul, mul_comm]
    have hc : (Z ∪ D).card ≤ S :=
      (card_le_card (union_subset (mem_powerset.mp hz) (hd'.trans sdiff_subset))).trans hs
    have hb := coeff_bound V (disjoint_sdiff.mono_right hd')
    exact mul_le_mul (hb.trans (pow_le_pow_right₀ (by norm_num) hc)) (h Z D he)
      (abs_nonneg _) (by positivity)
  · simpa [coeff_odd V Z D (Nat.not_even_iff_odd.mp he)] using
      (show 0 ≤ (2 : ℝ)^S * E by positivity)

theorem ratio_bound (hs : (active V).card ≤ S) (hf : 0 < fair V)
    {ρ₀ δ₀ E : ℝ} (hE : 0 ≤ E)
    (h : ∀ Z D : Finset (Fin m), Even D.card →
      |factor ρ δ Z D - low ρ₀ δ₀ Z D| ≤ E) :
    |actual ρ (pos ρ δ) (neg ρ δ) V / fair V -
      (1 + (gain V - (active V).card) * ρ₀ + sigma V * δ₀^2)| ≤ bound S * E := by
  let L := 1 + (gain V - (active V).card) * ρ₀ + sigma V * δ₀^2
  let A := actual ρ (pos ρ δ) (neg ρ δ) V
  have ha : |A - fair V * L| ≤ ((2 : ℝ)^S)^3 * E := by
    dsimp only [A, L]
    rw [actual_expansion, ← leading_terms hf]
    simp only [← sum_sub_distrib, ← sub_mul]
    exact sum_bound hs _ hE h
  rw [show A / fair V - L = (A - fair V * L) / fair V by field_simp,
    abs_div, abs_of_pos hf, div_le_iff₀ hf]
  calc
    _ ≤ ((2 : ℝ)^S)^3 * E := ha
    _ ≤ ((2 : ℝ)^S)^3 * E * (2^S * fair V) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow_mul_fair hs hf)
    _ = _ := by unfold bound; ring

theorem ratio_near_one (hs : (active V).card ≤ S) (hf : 0 < fair V)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hd : |δ| ≤ 1) :
    |actual ρ (pos ρ δ) (neg ρ δ) V / fair V - 1| ≤ bound S * (ρ + δ^2) := by
  simpa using ratio_bound hs hf (show 0 ≤ ρ + δ^2 by positivity)
    (fun _ _ he => factor_base_bound hr hr' hd he)

end Bias

/-- Uniform finite expansion for the normalized column mass itself. -/
theorem bias_actual_estimate (hs : (active V).card ≤ S) (hf : 0 < fair V)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hd : |δ| ≤ 1) :
    |actual ρ (pos ρ δ) (neg ρ δ) V / fair V -
        (1 + (gain V - (active V).card) * ρ + sigma V * δ^2)| ≤
      Bias.bound S * (2 * (ρ^2 + ρ * δ^2 + δ^4)) :=
  Bias.ratio_bound hs hf (mul_nonneg (by norm_num) (Bias.error_nonneg hr δ))
    (fun _ _ he => Bias.factor_error_bound hr hr' hd he)

end FiniteMath.Boundary.Expansion
end
