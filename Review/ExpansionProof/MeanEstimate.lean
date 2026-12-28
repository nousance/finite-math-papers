module

public import Review.ExpansionProof.MeanSum
public import Review.ExpansionProof.MeanSeries
public import Review.ExpansionProof.Mask
public import Review.ExpansionProof.MetricDefs
public import Review.ExpansionProof.Law

@[expose] public section

/-! # From fixed-row estimates to the normalized expectation -/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

namespace Mean

variable {m : ℕ} {c₂ c₃ lam ε ρ δ : ℝ}

/-- First fix a visibility mask and charge every valid row on the conditional
product law. Only masks on which the row estimates apply are counted. Then
average using the mask weights, without dividing by a mask probability. -/
theorem of_frequency (hc₂ : 0 < c₂) (hc : c₂ ≤ c₃ / 8) (hε : 0 < ε)
    (hm : LargeEnough c₂ ε m) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hd : |δ| ≤ 1 / 4) (hd' : |δ| ≤ ε / 16)
    (hfreq : ∀ Z : Mask m (m + 1), MaskGood lam Z →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.exp (c₂ * m) →
      ∀ v : Fin m → ℤ, primitive q v →
        prob 0 (1/2+δ) (1/2-δ) (fun x =>
          metricGood c₂ c₃ (mat (masked Z x)) ∧ kills q v (mat (masked Z x))) ≤
          ((if Even q then 2 else 1 : ℝ) / (q : ℝ)) ^ (m + 1) *
            Real.exp (lam * m * Real.log 2 + ((m : ℝ) + 1) *
              (2 * |δ| + (q : ℝ) * Real.exp (-(c₃ / 4 * m))))) :
    (∑ x : Sample m (m + 1), weight ρ (pos ρ δ) (neg ρ δ) x *
      (if full (mat x) ∧ metricGood c₂ c₃ (mat x) ∧ MaskGood lam (mask x)
        then (Y (Real.exp (c₂ * m)) (mat x) : ℝ) / K₂ (mat x) else 0)) ≤
      Real.exp ((lam * Real.log 2 + ε) * m) := by
  let f (x : Sample m (m + 1)) :=
    if full (mat x) ∧ metricGood c₂ c₃ (mat x) ∧ MaskGood lam (mask x)
      then (Y (Real.exp (c₂ * m)) (mat x) : ℝ) / K₂ (mat x) else 0
  have hmasked (Z : Mask m (m + 1)) :
      (∑ x, weight 0 (1/2+δ) (1/2-δ) x * f (masked Z x)) ≤
        Real.exp ((lam * Real.log 2 + ε) * m) := by
    by_cases hz : MaskGood lam Z
    · let A (x : Sample m (m + 1)) := mat (masked Z x)
      let E (x : Sample m (m + 1)) :=
        full (A x) ∧ metricGood c₂ c₃ (A x) ∧ MaskGood lam (mask (masked Z x))
      have hp : 0 ≤ 1/2 + δ := by linarith only [(abs_le.mp hd).1]
      have hb : 0 ≤ 1/2 - δ := by linarith only [(abs_le.mp hd).2]
      refine (count_mean_le (maskMat Z) (Real.exp (c₂ * m))
        (Real.exp ((lam * Real.log 2 + ε / 2) * m)) (weight 0 (1/2+δ) (1/2-δ)) A E
        (Real.exp_pos _).le ?_ ?_).trans (sum_cost hc₂ hε hm)
      · intro x hx v
        unfold A
        rw [kills_two_mask v (masked Z x), mask_masked_of_weight_ne_zero Z hx]
      · intro q hq v hv
        obtain ⟨hq₁, hq₂⟩ := mem_Icc.mp hq
        have hcq : (q : ℝ) ≤ Real.exp (c₂ * m) :=
          (Nat.le_floor_iff (Real.exp_pos _).le).mp hq₂
        refine le_trans ?_ ((hfreq Z hz q hq₁ hcq v hv).trans
          (mul_le_mul_of_nonneg_left (uniform_frequency hc hε hm hd' hcq) (by positivity)))
        unfold prob
        refine sum_le_sum fun x _ => ?_
        by_cases hx : E x ∧ kills q v (A x)
        · rw [ite_eq_left hx, ite_eq_left (And.intro hx.1.2.1 hx.2)]
        · rw [ite_eq_right hx]
          split
          · exact weight_nonneg le_rfl hp hb _
          · exact le_rfl
    · refine le_trans (b := 0) ?_ (Real.exp_pos _).le
      refine le_of_eq (sum_eq_zero fun x _ => ?_)
      by_cases hw : weight 0 (1/2+δ) (1/2-δ) x = 0
      · rw [hw, zero_mul]
      · simp [f, mask_masked_of_weight_ne_zero Z hw, hz]
  change (∑ x, weight ρ (pos ρ δ) (neg ρ δ) x * f x) ≤ _
  rw [sum_mask]
  calc
    _ ≤ ∑ Z : Mask m (m + 1), maskWeight ρ Z * Real.exp ((lam * Real.log 2 + ε) * m) :=
      sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left (hmasked Z) (maskWeight_nonneg hρ hρ' Z)
    _ = _ := by rw [← sum_mul, sum_maskWeight, one_mul]

end Mean

end FiniteMath.Boundary
end
