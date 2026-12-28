module

public import FiniteMath.ExactWalk.CountingMass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Mean rank increase for two independent sign patterns

The exponential moment is bounded by counting separately on each mask.
The tangent inequality for the logarithm at the resulting upper bound
then gives the mean rank estimate. All logarithms are natural.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

private theorem counting_log {Ω : Type} [Fintype Ω] (w a : Ω → ℝ) {B : ℝ}
    (hw : ∀ z, 0 ≤ w z) (hmass : (∑ z, w z) = 1)
    (ha : ∀ z, 0 < a z) (hB : 0 < B) (hbound : (∑ z, w z * a z) ≤ B) :
    (∑ z, w z * Real.log (a z)) ≤ Real.log B := by
  calc
    _ ≤ ∑ z, w z * (a z / B - 1 + Real.log B) := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hw z)
      have hh := Real.log_le_sub_one_of_pos (div_pos (ha z) hB)
      rw [Real.log_div (ha z).ne' hB.ne'] at hh
      exact sub_le_iff_le_add.mp hh
    _ = (∑ z, w z * a z) / B - 1 + Real.log B := by
      simp only [mul_add, mul_sub, mul_one, ← mul_div_assoc, sum_add_distrib,
        sum_sub_distrib, ← sum_div, ← sum_mul, hmass, one_mul]
    _ ≤ Real.log B := by
      have hh := (div_le_one hB).mpr hbound
      linarith only [hh]

/-- If every positive atom lies in one affine fiber of C, each atom has mass
at most S / 2^h, and there are at most 2^m product masks, the mean rank
increase is at most m − h + 2 log S / log 2. Here h is the nullity of C. -/
theorem counting_bound {J : Type} [Fintype J] {t h m : ℕ}
    (C : Matrix (Fin t) J ℝ) (μ : (J → Bit) → ℝ) (S : ℝ)
    (hS : 0 < S) (hcard : Fintype.card J = t + h) (hrank : C.rank = t)
    (hnonneg : ∀ x, 0 ≤ μ x) (hmass : (∑ x, μ x) = 1)
    (hatom : ∀ x, μ x ≤ S / 2 ^ h)
    (haff : ∃ b, ∀ x, 0 < μ x → C *ᵥ vec x = b)
    (hmasks : (masks μ).card ≤ 2 ^ m) :
    Real.log 2 * (∑ x, ∑ y, μ x * μ y * (extra C (x + y) : ℝ)) +
        (h : ℝ) * Real.log 2 ≤ 2 * Real.log S + (m : ℝ) * Real.log 2 := by
  let w := fun z : (J → Bit) × (J → Bit) => μ z.1 * μ z.2
  let a := fun z : (J → Bit) × (J → Bit) => (2 : ℝ) ^ (extra C (z.1 + z.2) + h)
  have hw : ∀ z, 0 ≤ w z := fun z => mul_nonneg (hnonneg z.1) (hnonneg z.2)
  have hsum : (∑ z, w z) = 1 := by
    simp only [Fintype.sum_prod_type, w, ← mul_sum, hmass, mul_one]
  have hb : (∑ z, w z * a z) ≤ S ^ 2 * 2 ^ m := by
    rw [Fintype.sum_prod_type]
    exact counting_exponential C μ S hcard hrank hnonneg hatom haff hmasks
  calc
    _ = ∑ z, w z * Real.log (a z) := by
      have he : (∑ z : (J → Bit) × (J → Bit), w z * (extra C (z.1 + z.2) : ℝ)) =
          ∑ x, ∑ y, μ x * μ y * (extra C (x + y) : ℝ) := by
        rw [Fintype.sum_prod_type]
      rw [← he, ← one_mul ((h : ℝ) * Real.log 2), ← hsum,
        mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [show a z = (2 : ℝ) ^ (extra C (z.1 + z.2) + h) from rfl,
        Real.log_pow, Nat.cast_add]
      ring
    _ ≤ Real.log (S ^ 2 * 2 ^ m) :=
      counting_log w a hw hsum (fun _ => by unfold a; positivity) (by positivity) hb
    _ = 2 * Real.log S + (m : ℝ) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Nat.cast_ofNat]

end LazyWalk.Exact
