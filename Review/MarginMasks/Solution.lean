module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Review.MarginGoodProof.MasksAnswer

@[expose] public section

/-! # An estimate for many masks

Paper 8, Lemma 6.2. The group is the product of the cyclic groups of orders 2^(t_l).
The rows are indexed by a finite set I and their entries are drawn independently
and uniformly from the group. -/

noncomputable section
namespace FiniteMath.Verification.MarginMasks
open Finset
open scoped Classical

/-- The product of cyclic groups with the prescribed precisions. -/
abbrev Group {r : ℕ} (t : Fin r → ℕ) := (l : Fin r) → ZMod (2 ^ t l)

/-- The sum of the entries on the rows selected by a mask. -/
def maskSum {r : ℕ} {t : Fin r → ℕ} {I : Type} [Fintype I] (v : I → Group t) (x : I → Bool) :
    Group t := ∑ i, if x i then v i else 0

/-- Lemma 6.2. The left side is the fraction of the lists v for which the mass of
the masks with sum in A is at least τ. -/
theorem masks {r : ℕ} (t : Fin r → ℕ) {I : Type} [Fintype I]
    (ν : (I → Bool) → ℝ) {ν₀ τ : ℝ} (nonneg : ∀ x, 0 ≤ ν x) (total : ∑ x, ν x ≤ 1)
    (atoms : ∀ x, ν x ≤ ν₀) {j : ℕ} (hj : 1 ≤ j) (hτ : 0 < τ) (large : 2 ^ (j + 1) * ν₀ ≤ τ)
    (A : Finset (Group t)) :
    (#{v : I → Group t | τ ≤ ∑ x, if maskSum v x ∈ A then ν x else 0} : ℝ) /
        Fintype.card (I → Group t) ≤
      (2 * ((#A : ℝ) / Fintype.card (Group t)) / τ) ^ j := by
  exact MarginGood.masks_answer t ν nonneg total atoms hτ large A

end FiniteMath.Verification.MarginMasks
