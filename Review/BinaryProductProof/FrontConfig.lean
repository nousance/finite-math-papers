module

public import Review.BinaryProductProof.FrontConfigBasis
public import Review.BinaryProductProof.FrontGraphs

@[expose] public section

/-! # The sizes of a set of zero-one functions with a triangle

The two sizes are at most the numbers of cliques and of stable sets of one graph, and so they
lie below an element of `F_m`. -/

noncomputable section
namespace SignProjection.Front

open Set Module
open scoped Classical

variable {m : ℕ} {X : Type} [Fintype X] {Φ : Set (X → ℝ)}

/-- Proposition 12. -/
theorem Config.below (c : Config m Φ) {φ : Fin m → X → ℝ} (f : Flag Φ φ) :
    ∃ b, Φ.ncard = 2*b ∧ Below m (Fintype.card X, b) := by
  obtain ⟨points, functions⟩ := c.sizes f (lex_weight m)
  obtain ⟨-, p, -⟩ := f
  have half := c.half p
  rw [half] at functions
  refine ⟨_, half, ?_⟩
  have := graph_below (graph (lex m) φ)
  rw [Fintype.card_fin] at this
  exact this.mono ⟨points, Nat.le_of_mul_le_mul_left functions two_pos⟩

end SignProjection.Front
