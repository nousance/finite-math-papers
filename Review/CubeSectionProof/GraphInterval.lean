module

public import Review.CliqueCountProof.CliqueSecond
public import Review.CubeSectionProof.CliqueSections

@[expose] public section
/-!
# The initial interval of cube-section sizes

Every positive integer up to the end of the first interval of clique
counts is the size of a linear section of the same dimension.
-/
noncomputable section
namespace CliqueCounts
open Filter
open scoped Topology

theorem cube_endpoint (n : ℕ) : ∀ x, 1 ≤ x → x ≤ endpoint n → attained n x :=
  transfer_interval (fun y hy ht => mem_spectrum.mp (initial_endpoint n y hy ht))

/-- The interval has the same second-order expansion as for graphs. -/
theorem cube_interval :
    ∃ M : ℕ → ℕ, (∀ k y, 1 ≤ y → y ≤ M k → attained k y) ∧
      ∀ᶠ k : ℕ in atTop, Window.Expansion k (Real.logb 2 (M k)) :=
  ⟨endpoint,cube_endpoint,second_order.mono fun _ h => h.2.2⟩

end CliqueCounts
