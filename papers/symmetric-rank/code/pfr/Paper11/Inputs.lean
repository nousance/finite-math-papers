module

public import Paper11.SharpRate.Solution
public import Review.SymmCountRectangle.Solution
public import Review.SymmCountRecovery.Solution
public import Review.SymmCountNaming.Solution

@[expose] public section

/-! # Three inputs to the counting proof with the additive covering theorem supplied -/

namespace FiniteMath.Verification
open scoped Classical Pointwise

namespace SymmCountRectangle

/-- The polynomial-density rational rectangle of Section 6. -/
theorem rectangle_unconditional :
    ∃ β : ℝ, 0 < β ∧ ∀ A : ℝ, 1 ≤ A → ∃ (B : ℝ) (s₀ : ℕ), ∀ s : ℕ, s₀ ≤ s →
      ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (C : Matrix X Y ℚ),
      (C.rank : ℝ) ≤ A*s →
      (∀ (n : ℕ) (I : Fin n → X) (J : Fin n → Y), Function.Injective I → Function.Injective J →
        height (C.submatrix I J).det ≤ ((s:ℝ)+2)^(A*s)) →
      ∀ (E : Finset (X × Y)), (∀ q ∈ E, C q.1 q.2 = 0) →
      ∀ δ : ℝ, (s:ℝ)^(-β) ≤ δ → δ * (Fintype.card X * Fintype.card Y) ≤ E.card →
      ∃ (X' : Finset X) (Y' : Finset Y), X'.Nonempty ∧ Y'.Nonempty ∧
        (∀ x ∈ X', ∀ y ∈ Y', C x y = 0) ∧
        δ/2 * (X'.card * Y'.card) ≤ ((E.filter fun q => q.1 ∈ X' ∧ q.2 ∈ Y').card : ℝ) ∧
        Real.logb 2 (Fintype.card X / X'.card) ≤ B * (s:ℝ)^(1-β) ∧
        Real.logb 2 (Fintype.card Y / Y'.card) ≤ B * (s:ℝ)^(1-β) :=
  rectangle 3 _ (Paper11.covering 3)

end SymmCountRectangle

namespace SymmCountRecovery

/-- The two sample recovery estimates at every prime, with the quadratic threshold. -/
theorem recovery_unconditional (p : ℕ) [Fact p.Prime] :
    ∃ β : ℝ, 0 < β ∧ HeavyRestrictions p β ∧ SampleRecovery p β :=
  recovery p _ (Paper11.covering p)

end SymmCountRecovery

namespace SymmCountNaming

/-- A single sequence of catalogues for every nonempty cube set. -/
theorem naming_unconditional :
    ∃ (K : ℝ) (𝒞 : ∀ s : ℕ, Finset (Submodule ℚ (Fin s → ℚ))),
      (∀ s : ℕ, 1 ≤ s → Names (𝒞 s) (K*((s:ℝ)^2*omega s)) (K*(s/bigT s)) (K*(s*omega s))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → Names (𝒞 s) (ε*(s:ℝ)^2) (ε*s) (ε*s) :=
  naming 3 _ (Paper11.covering 3)

end SymmCountNaming

end FiniteMath.Verification
