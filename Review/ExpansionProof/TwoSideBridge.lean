module

public import Review.ExpansionProof.TwoSideDefs
public import Review.ExpansionProof.SquareDefs
public import Review.ExpansionProof.Deletion
public import Review.ExpansionProof.LawBridge

@[expose] public section

/-! # The events used to transfer a square estimate to two fixed deficits -/

noncomputable section
namespace FiniteMath.Boundary

open Finset FiniteMath.Review
open scoped Classical

variable {m l n : ℕ}

/-- Number of nonzero coordinates. -/
def twoSupport (u : Fin n → ℝ) : ℕ :=
  (univ.filter fun i => u i ≠ 0).card

/-- A long projected relation with an atom above the threshold at some center.
The target space accounts for rows whose values have already been fixed. -/
def twoProjected (ρ δ d : ℝ) (s : ℕ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin l))) (x : Sample m l) : Prop :=
  ∃ u : Fin m → ℝ, (∑ i, u i ^ 2) = 1 ∧ s < twoSupport u ∧
    WithLp.toLp 2 (fun j => ∑ i, (vector (x j) i : ℝ) * u i) ∈ V ∧
    ∃ z, d < ExpansionInput.freshAtom ρ δ u z

/-- On the retained square an unnormalized normal and the zero center suffice. -/
def twoBad (ρ δ d : ℝ) (s : ℕ) (Y : Sample n n) : Prop :=
  ∃ u, normal Y u ∧ s < twoSupport u ∧ d < ExpansionInput.freshAtom ρ δ u 0

/-- The common square of the spanning rows and columns is singular and pair-free.
It has a long relation on either side, and every relation persists on its strip. -/
def twoSquare (t s : ℕ) (x : Sample m l) (I : Finset (Fin m)) (J : Finset (Fin l)) : Prop :=
  ∃ hi : I.card = t+1, ∃ hj : J.card = t+1,
    let r := I.orderEmbOfFin hi
    let c := J.orderEmbOfFin hj
    let Y := subSample r c x
    (¬ full (mat Y) ∧ pairFree Y) ∧
    (∃ u, normal Y u ∧ s < twoSupport u) ∧
    (∃ v, normal (transpose Y) v ∧ s < twoSupport v) ∧
    (∀ u, normal Y u → normal (subSample r id x) u) ∧
    (∀ v, normal (transpose Y) v → normal (subSample c id (transpose x)) v)

end FiniteMath.Boundary
end
