module

public import Review.CubeSectionThresholdProof.OrderUpper
public import Review.CubeSectionThresholdProof.OrderLower

@[expose] public section

/-! # The order type of the densities is `ω^ω + 1` (Theorem 1.5, first item) -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionOrderType.Rank

open Ordinal
open scoped Classical

/-- Theorem 1.5, first item, the statement `order_type`. -/
theorem order_type (X : Set ℝ) (hG : graphDensities ∪ {0} ⊆ X) (hS : X ⊆ sectionDensities) :
    (¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ X) ∧
    Nonempty (OrderDual X ≃o Set.Iio (ω ^ ω + 1 : Ordinal.{0})) := by
  have hb := densities_bounded.mono hS le_rfl
  obtain ⟨o, ho, ⟨e⟩⟩ := hb.iso
  have hl : ω ^ ω + 1 ≤ o := lower e (hG (Or.inr rfl)) fun D => by
    obtain ⟨g, hg, hm⟩ := graph_lower D
    exact ⟨g, hg, fun u hu => ⟨hG (Or.inl (hm u hu)), graph_pos (hm u hu)⟩⟩
  exact ⟨hb.no_sequence, ⟨ho.antisymm hl ▸ e⟩⟩

end FiniteMath.Verification.CubeSectionOrderType.Rank
