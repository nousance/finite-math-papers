module

public import Review.BlocksBudgetProof.Lists
public import Review.LostBudgetProof.Log

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Lower bounds for every list of sizes -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

/-- T^(-1/2) for h ≤ 2 and √(log(2T)/T) for h ≥ 3. -/
def rateAny (h T : ℕ) : ℝ := if h ≤ 2 then (T:ℝ)^(-(1/2:ℝ)) else √(Real.log (2*T)/T)

theorem rateAny_pos {h T : ℕ} (hT : 1 ≤ T) : 0 < rateAny h T := by
  have T1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  unfold rateAny
  split_ifs
  · positivity
  · exact Real.sqrt_pos.mpr (div_pos (Real.log_pos (by linarith)) (by linarith))

theorem labels_lower (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a : ℝ, 0 < a ∧ ∀ T : ℕ, 1 ≤ T →
    ENNReal.ofReal (a * rateAny h T) ≤ LostBudget.riskAny (G0 (Fin m)) h T := by
  by_cases h2 : h ≤ 2
  · obtain ⟨a, a0, ha⟩ := LostBudget.lower_one m h hm hh
    exact ⟨a, a0, fun T hT => by rw [rateAny, if_pos h2]; exact ha id T hT⟩
  · obtain ⟨a, a0, ha⟩ := LostBudget.lower_log m h hm (by omega)
    exact ⟨a, a0, fun T hT => by rw [rateAny, if_neg h2]; exact ha id T hT (by omega)⟩

theorem lower_balanced (m b h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a : ℝ, 0 < a ∧
    ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ T : ℕ, 1 ≤ T →
      ENNReal.ofReal (a * rateAny h T) ≤ riskAny R b h T := by
  obtain ⟨a, a0, ha⟩ := labels_lower m h hm hh
  refine ⟨a/2, by positivity, fun R hR T hT => ?_⟩
  have := any_balanced (mul_pos a0 (rateAny_pos hT)) (ha T hT) hR b
  rwa [mul_div_right_comm] at this

theorem lower_drawn (m b h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ a : ℝ, 0 < a ∧
    ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ w : Blk (Fin m) b → ℝ, weights w → ∀ T : ℕ, 1 ≤ T →
      ENNReal.ofReal (a * rateAny h T) ≤ riskDrawnAny R w h T := by
  obtain ⟨a, a0, ha⟩ := labels_lower m h hm hh
  refine ⟨a/2, by positivity, fun R hR w hw T hT => ?_⟩
  have := any_drawn (mul_pos a0 (rateAny_pos hT)) (ha T hT) hR hw
  rwa [mul_div_right_comm] at this

end Budget
end ChangingBlocks
