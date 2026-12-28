module

public import Review.BlocksBudgetProof.Several
public import Review.LostBudgetProof.TwoFinal
public import Review.LostBudgetProof.LogUpper

set_option linter.unusedSectionVars false
@[expose] public section

/-! # Corollary 4.6 for groups of several sizes -/

noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace ChangingBlocks
namespace Budget
open Rates Fit Transfer Design

theorem labels_upper (m h : ℕ) (hm : 2 ≤ m) (hh : 1 ≤ h) : ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T →
    LostBudget.riskAny (G0 (Fin m)) h T ≤ ENNReal.ofReal (C * rateAny h T) := by
  by_cases h2 : h ≤ 2
  · obtain rfl | rfl : h = 1 ∨ h = 2 := by omega
    · obtain ⟨C, hC⟩ := LostBudget.upper_one m hm
      exact ⟨C, fun T hT => by rw [rateAny, if_pos h2]; exact hC id T hT⟩
    · obtain ⟨_, C, _, hC⟩ := LostBudget.two_types m hm
      exact ⟨C, fun T hT => by rw [rateAny, if_pos h2]; exact (hC id T hT (largest_id (by omega))).2⟩
  · obtain ⟨C, hC⟩ := LostBudget.upper_log m h hm hh
    exact ⟨C, fun T hT => by rw [rateAny, if_neg h2]; exact hC id T hT⟩

theorem several_balanced (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h)
    (hh : 2*h < bound m b) :
    ∃ a C : ℝ, 0 < a ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ T : ℕ, 1 ≤ T →
      ENNReal.ofReal (a * rateAny h T) ≤ riskAny R b h T ∧
        riskAny R b h T ≤ ENNReal.ofReal (C * rateAny h T) := by
  obtain ⟨a, a0, ha⟩ := lower_balanced m b h (by omega) h0
  obtain ⟨C, hC⟩ := upper_balanced m b h hb hm h0 hh (labels_upper _ h (by omega) h0)
  exact ⟨a, C, a0, fun R hR T hT => ⟨ha R hR T hT, hC R hR T hT⟩⟩

theorem several_drawn (m b h : ℕ) (hb : 2 ≤ b) (hm : b < m) (h0 : 1 ≤ h)
    (hh : 2*h < bound m b) (w : Blk (Fin m) b → ℝ) (hw : weights w) :
    ∃ a C : ℝ, 0 < a ∧ ∀ R : Kind (Fin m), R = lost ∨ R = pooled → ∀ T : ℕ, 1 ≤ T →
      ENNReal.ofReal (a * rateAny h T) ≤ riskDrawnAny R w h T ∧
        riskDrawnAny R w h T ≤ ENNReal.ofReal (C * rateAny h T) := by
  obtain ⟨a, a0, ha⟩ := lower_drawn m b h (by omega) h0
  obtain ⟨C, hC⟩ := upper_drawn m b h hb hm
    (upper_balanced m b h hb hm h0 hh (labels_upper _ h (by omega) h0)) hw
  exact ⟨a, C, a0, fun R hR T hT => ⟨ha R hR w hw T hT, hC R hR T hT⟩⟩

end Budget
end ChangingBlocks
