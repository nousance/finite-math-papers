module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Review.SquaresRangeProof.Range

@[expose] public section

/-! # Where three rows suffice

Companion to Paper 8, What makes a dense random regular digraph singular?, the proposition on the
range of densities. mu = 3 p (1 - p) log 3 is the exponent of the number of completions of three
rows and H is the binary entropy in nats. -/

noncomputable section
namespace FiniteMath.Verification.SquaresRange
open Finset
open scoped Classical

def H (p : ℝ) : ℝ := -p * Real.log p - (1 - p) * Real.log (1 - p)

def mu (p : ℝ) : ℝ := 3 * (p * (1 - p)) * Real.log 3

/-- The inequality mu > H holds exactly on one open interval, symmetric about 1/2. -/
theorem interval : ∃ s : ℝ, 0 < s ∧ s < 1 / 6 ∧
    ∀ p : ℝ, 0 < p → p < 1 → (H p < mu p ↔ s < p ∧ p < 1 - s) := by
  obtain ⟨s, h0, h6, h⟩ := SquaresRg.range
  refine ⟨s, h0, h6, fun p a b => ?_⟩
  rw [← h p a b, SquaresRg.gap_eq, sub_pos]; rfl

/-- The gap has a positive minimum on [1/6, 5/6]. -/
theorem minimum : ∃ x : ℝ, 1 / 6 ≤ x ∧ x ≤ 5 / 6 ∧ 0 < mu x - H x ∧
    ∀ p : ℝ, 1 / 6 ≤ p → p ≤ 5 / 6 → mu x - H x ≤ mu p - H p := by
  obtain ⟨x, a, b, c, h⟩ := SquaresRg.positive_min
  simp only [SquaresRg.gap_eq] at c h
  exact ⟨x, a, b, c, h⟩

end FiniteMath.Verification.SquaresRange
