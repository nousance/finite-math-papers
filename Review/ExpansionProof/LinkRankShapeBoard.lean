module

public import Review.ExpansionProof.LinkRankShape

@[expose] public section

/-! # The three remaining shapes of a rank-four array -/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Module Expansion
open scoped Classical Matrix

variable {m n : ℕ}

/-- Each column type contributes an antipodal pair to the column span.
Five row types thus allow at most six column types, and six allow at most five. -/
theorem opposite_bound {x : SignArray m n} (hr : (signMatrix x).rank = 4)
    (ht : 4 < types (signMatrix x)) :
    types (signMatrix x)ᵀ ≤ 6 ∧
      (6 ≤ types (signMatrix x) → types (signMatrix x)ᵀ ≤ 5) := by
  have hd := (Matrix.finrank_span_range_col _).trans hr
  have hm : 0 < m := by
    have := (signMatrix x).rank_le_height
    omega
  have hl : 2 * types (signMatrix x)ᵀ ≤
      (Core.accepted (Submodule.span ℝ (Set.range (signMatrix x).col))).card :=
    twice_classes_le (fun i j => x j i : SignArray n m) hm
  obtain ⟨hu, hu'⟩ := shape_bound hd ht
  refine ⟨by omega, fun h6 => ?_⟩
  have := hu' h6
  omega

/-- If both sides have more types than the rank, deleting signed copies
leaves a five-by-five, five-by-six or six-by-five array. -/
theorem rank_four_shapes (x : SignArray m n) (hr : (signMatrix x).rank = 4)
    (ha : 4 < types (signMatrix x)) (hb : 4 < types (signMatrix x)ᵀ) :
    (types (signMatrix x) = 5 ∧ types (signMatrix x)ᵀ = 5) ∨
    (types (signMatrix x) = 5 ∧ types (signMatrix x)ᵀ = 6) ∨
    (types (signMatrix x) = 6 ∧ types (signMatrix x)ᵀ = 5) := by
  have h := opposite_bound hr ha
  have ht : types (signMatrix x) ≤ 6 :=
    (opposite_bound (x := fun i j => x j i) ((Matrix.rank_transpose _).trans hr) hb).1
  omega

end FiniteMath.Boundary.Links.Fiber
end
