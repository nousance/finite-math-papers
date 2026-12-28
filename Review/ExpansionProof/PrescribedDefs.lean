module

public import Review.ExpansionProof.TwoSideBridge
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-! # Two-sided exclusions for matrices with prescribed real entries -/

noncomputable section
namespace FiniteMath.Boundary

open Filter
open scoped Matrix

namespace Prescribed

abbrev Block (p q : ℕ) := Matrix (Fin p) (Fin q) ℝ

variable {m l p q : ℕ}

/-- Every nonzero left relation needs more than s of the random rows.
This condition also excludes a relation on the prescribed rows alone. -/
def longLeft {ι : Type} (s : ℕ) (A : Matrix (Fin p ⊕ Fin m) ι ℝ) : Prop :=
  ∀ u, u ᵥ* A = 0 → u ≠ 0 → s < twoSupport (u ∘ Sum.inr)

/-- The fixed corner, top strip and left strip have arbitrary real entries. -/
def array (C : Block p q) (F : Block p l) (G : Block m q) (x : Sample m l) :=
  Matrix.fromBlocks C F G (realMat x)

/-- Both exclusions refer only to support on the random side of a relation. -/
def event (t s : ℕ) (C : Block p q) (F : Block p l) (G : Block m q) (x : Sample m l) : Prop :=
  let A := array C F G x
  A.rank ≤ t ∧ longLeft s A ∧ longLeft s Aᵀ

/-- Uniform all-center test for random rows with images in a fixed target
of dimension at most k. The fresh atom threshold is d and the error is e. -/
def AtomBound (ρ δ d e : ℝ) (s m l k : ℕ) : Prop :=
  ∀ V : Submodule ℝ (EuclideanSpace ℝ (Fin l)), Module.finrank ℝ V ≤ k →
  prob ρ (pos ρ δ) (neg ρ δ) (twoProjected (m := m) ρ δ d s V) ≤ e

end Prescribed

/-- The support cutoff precedes the exponential slack and the border cap.
The density window is also independent of the cap on the prescribed sizes. -/
def PrescribedTail : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∀ T : ℝ, 0 ≤ T →
  ∃ s : ℕ, 2 ≤ s ∧ ∀ c : ℝ, (1/2 : ℝ)^(a+b-1) < c →
  ∃ w : ℝ, 0 < w ∧ ∀ K : ℕ, ∀ᶠ t : ℕ in atTop,
  ∀ p q m l : ℕ, p ≤ K → q ≤ K → p + m = t + a → q + l = t + b →
  ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (t : ℝ)*δ^2 ≤ T →
  ∀ (C : Prescribed.Block p q) (F : Prescribed.Block p l) (G : Prescribed.Block m q),
    prob ρ (pos ρ δ) (neg ρ δ) (Prescribed.event t s C F G) ≤ c^t

end FiniteMath.Boundary
end
