module

public import Review.CubeSectionThresholdProof.OrderType

@[expose] public section

noncomputable section
namespace FiniteMath.Verification.CubeSectionOrderType

open Ordinal
open scoped Classical

/-- Lemma 12.1: a sum of at least one and at most `T` numbers `2^(-i)`, repetitions allowed, that is at
most one lies in `B_T`. The set `B_T` contains no infinite increasing sequence, and read from its
largest element down it has an order type `o ≤ ω^T`. -/
theorem weight_type (T : ℕ) (hT : 1 ≤ T) :
    (∀ E : List ℕ, 1 ≤ E.length → E.length ≤ T → (E.map ((1/2 : ℝ) ^ ·)).sum ≤ 1 →
      (E.map ((1/2 : ℝ) ^ ·)).sum ∈ fewOnes T) ∧
    (¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ fewOnes T) ∧
    ∃ o ≤ (ω ^ (T : Ordinal.{0}) : Ordinal.{0}), Nonempty (OrderDual (fewOnes T) ≃o Set.Iio o) := by
  have _ := hT
  exact Rank.weight_type T

#print axioms weight_type

/-- Theorem 1.5, first item: every `X` with `𝒢 ∪ {0} ⊆ X ⊆ 𝒮` contains no infinite increasing
sequence, and `X` read from its largest element down, the order dual of `X`, is isomorphic to the
ordinals below `ω^ω + 1`. -/
theorem order_type (X : Set ℝ) (hG : graphDensities ∪ {0} ⊆ X) (hS : X ⊆ sectionDensities) :
    (¬ ∃ f : ℕ → ℝ, StrictMono f ∧ ∀ n, f n ∈ X) ∧
    Nonempty (OrderDual X ≃o Set.Iio (ω ^ ω + 1 : Ordinal.{0})) := by
  exact Rank.order_type X hG hS

#print axioms order_type

end FiniteMath.Verification.CubeSectionOrderType
