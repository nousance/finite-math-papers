module

public import Review.BinaryProductProof.LongRange

@[expose] public section

/-! # Retaining every column after a small rank-lowering deletion

A nonzero vector in the column span vanishes under projection away
from its support. When that support is smaller than the distance of a
closest pair, the projection still distinguishes every oriented column.
-/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

variable {D : Cut} {h : ℕ}

/-- The unconditional rank-h bound after deleting the support of v. -/
theorem retained (D : Cut) (rank : D.S.rank ≤ h+1) (hs : 5 ≤ h)
    (v : D.S.I → ℝ) (mem : v ∈ space D.S.B) (ne : v ≠ 0)
    (few : (disagreements v 0).card < 2*D.a₁) :
    (2*D.S.a - (disagreements v 0).card)*D.S.b ≤ 2*h*H h := by
  let E := disagreements v 0
  have keep : #(project Eᶜ D.S.B) = #D.S.B := by
    apply card_image_iff.mpr
    intro f hf g hg eq
    by_contra diff
    have sub : disagreements f g ⊆ E := by
      intro i hi
      by_contra miss
      exact (mem_disagreements i f g).mp hi (congrFun eq ⟨i, mem_compl.mpr miss⟩)
    exact few.not_ge (D.a₁_count.ge.trans ((D.minimal.least f hf g hg diff).trans
      (card_le_card sub)))
  have drop : dim (project Eᶜ D.S.B) ≤ h := by
    have killed : (⟨v, mem⟩ : space D.S.B) ∈ LinearMap.ker (projection Eᶜ D.S.B) := by
      rw [LinearMap.mem_ker]
      funext i
      exact not_not.mp fun bad => mem_compl.mp i.property
        ((mem_disagreements i.val v 0).mpr bad)
    have pos : Module.finrank ℝ (LinearMap.ker (projection Eᶜ D.S.B)) ≠ 0 := by
      intro zero
      rw [Submodule.finrank_eq_zero.mp zero, Submodule.mem_bot] at killed
      exact ne (congrArg Subtype.val killed)
    have := rank_nullity Eᶜ D.S.B
    change dim D.S.B ≤ h+1 at rank
    omega
  have cap := oriented_bound h _ (signs_project Eᶜ D.S.signs)
    (separates_project Eᶜ D.S.sep) (closed_project Eᶜ D.S.closed) drop
  rw [Fintype.card_coe, card_compl, D.S.card_a, keep, D.S.card_b,
    pow_step (show 1 ≤ h by omega)] at cap
  unfold H
  nlinarith only [cap]

/-- The cancellation estimate and the width bound force the loss on
the closest pair to be at most three times the projected loss. -/
theorem small_loss {u : ℕ} (hs : 5 ≤ h) (rank : D.S.rank ≤ h+1)
    (large : (h+2)*3*2^(h-2) ≤ D.S.a * D.S.b)
    (slack : u * D.S.b < 2*H h)
    (v : D.S.I → ℝ) (mem : v ∈ space D.S.B) (ne : v ≠ 0)
    (bound : 3*(disagreements v 0).card ≤ 6*u + 4*D.a₁) : D.a₁ ≤ 3*u := by
  by_contra! bad
  have cap := retained D rank hs v mem ne (by omega)
  have rows : 4*D.S.a ≤ 3*(2*D.S.a - (disagreements v 0).card) + 6*u := by
    have := D.a_le
    have := D.a_eq
    omega
  have step : H h = 2^(h-2)*2 := pow_step (show 1 ≤ h-1 by omega)
  rw [step] at cap slack
  nlinarith only [cap, slack, large, Nat.mul_le_mul_right D.S.b rows]

end SignProjection.Length
end
