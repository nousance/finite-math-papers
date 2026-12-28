module

public import Review.ExpansionProof.Mean
public import Review.ExpansionProof.Quotient

@[expose] public section

/-! # From the normalized mean to a large-exponent tail -/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

variable {m : ℕ} {ρ δ c₂ c₃ lam ε κ z : ℝ}

/-- The multiplication form of Markov's inequality does not require division
by the threshold. Its lower estimate is needed only on the retained event. -/
theorem mean_markov_of_lower
    (hw : ∀ x : Sample m (m + 1), 0 ≤ weight ρ (pos ρ δ) (neg ρ δ) x)
    (hmean :
      (∑ x : Sample m (m + 1), weight ρ (pos ρ δ) (neg ρ δ) x *
        (if full (mat x) ∧ metricGood c₂ c₃ (mat x) ∧ MaskGood lam (mask x)
          then (Y (Real.exp (c₂ * m)) (mat x) : ℝ) / K₂ (mat x) else 0)) ≤
        Real.exp ((lam * Real.log 2 + ε) * m))
    (hlower : ∀ x : Sample m (m + 1),
      (full (mat x) ∧ metricGood c₂ c₃ (mat x) ∧ MaskGood lam (mask x)) →
      largeExponent κ (mat x) →
      (¬ ∃ p : ℕ, p.Prime ∧ z < (p : ℝ) ∧ deficient p (mat x)) →
      z / 2 ≤ (Y (Real.exp (c₂ * m)) (mat x) : ℝ) / K₂ (mat x)) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m + 1) =>
      (full (mat x) ∧ metricGood c₂ c₃ (mat x) ∧ MaskGood lam (mask x)) ∧
        largeExponent κ (mat x) ∧
        ¬ ∃ p : ℕ, p.Prime ∧ z < (p : ℝ) ∧ deficient p (mat x)) * (z / 2) ≤
      Real.exp ((lam * Real.log 2 + ε) * m) := by
  unfold prob
  rw [sum_mul]
  refine le_trans (sum_le_sum fun x _ => ?_) hmean
  split
  · rename_i hx
    obtain ⟨hg, hA, hp⟩ := hx
    rw [ite_eq_left hg]
    exact mul_le_mul_of_nonneg_left (hlower x hg hA hp) (hw x)
  · rw [zero_mul]
    exact mul_nonneg (hw x) (by split <;> positivity)

/-- The two numerical cutoffs force enough characters on a large-exponent
sample if every deficient prime is at most z. -/
theorem mean_markov (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hd : |δ| ≤ 1 / 4)
    (hmean :
      (∑ x : Sample m (m + 1), weight ρ (pos ρ δ) (neg ρ δ) x *
        (if full (mat x) ∧ metricGood c₂ c₃ (mat x) ∧ MaskGood lam (mask x)
          then (Y (Real.exp (c₂ * m)) (mat x) : ℝ) / K₂ (mat x) else 0)) ≤
        Real.exp ((lam * Real.log 2 + ε) * m))
    (hz : 1 ≤ z) (hzk : z ≤ Real.exp (κ * m)) (hB : 2 * z ^ 2 ≤ Real.exp (c₂ * m)) :
    prob ρ (pos ρ δ) (neg ρ δ) (fun x : Sample m (m + 1) =>
      (full (mat x) ∧ metricGood c₂ c₃ (mat x) ∧ MaskGood lam (mask x)) ∧
        largeExponent κ (mat x) ∧
        ¬ ∃ p : ℕ, p.Prime ∧ z < (p : ℝ) ∧ deficient p (mat x)) * (z / 2) ≤
      Real.exp ((lam * Real.log 2 + ε) * m) := by
  have hd' : |δ| ≤ 1 / 2 := hd.trans (by norm_num)
  exact mean_markov_of_lower (weight_nonneg hρ (pos_nonneg hρ' hd') (neg_nonneg hρ' hd'))
    hmean fun _ _ hA hp => hA.count_lower hz hzk hB hp

end FiniteMath.Boundary
end
