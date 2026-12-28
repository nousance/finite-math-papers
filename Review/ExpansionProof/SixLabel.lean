module

public import Review.ExpansionProof.SixLabelFiber
public import Review.ExpansionProof.SixLabelCoverage
public import Review.ExpansionProof.SixthDefs

@[expose] public section

/-!
# The five- and six-label counts

Dimension four and exactly eight accepted signs force four basis pairs.
We count all choices of their projective columns, including repeated
columns, and all orientations. Every space has exactly 384 presentations.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Module Finset Function Core
open scoped Classical

variable {m : ℕ}

open FourCube

/-- The unrestricted dimension-four count, retaining all signed copies. -/
theorem fourSpaces_count (m : ℕ) :
    (fourSpaces m).card * 384 =
      (2 * (hits m 4 8 - hits m 4 4) - hits m 8 8) * 2 ^ m := by
  have h : ((oneSide m false ∪ oneSide m true) ×ˢ (univ : Finset (Fin m → Bool))).card =
      (arrays m).card := by
    apply card_equiv (assemble m)
    intro z
    rw [mem_product, mem_sides, arrays, mem_filter, rays_assemble]
    simp
  rw [card_product, sides_card, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, arrays_card] at h
  exact h.symm

/-- Five active labels, one equation, half the pivot bound. -/
theorem five_count : (fourSpaces 5).card = 80 := by
  apply Nat.mul_right_cancel (show 0 < 384 by decide)
  rw [fourSpaces_count]
  decide

theorem six_space_count : (fourSpaces 6).card = 3840 := by
  apply Nat.mul_right_cancel (show 0 < 384 by decide)
  rw [fourSpaces_count]
  decide

theorem six_planes_eq :
    (fullPlanes 6).filter (fun V => fair V = 1/8) = fourSpaces 6 := by
  ext V
  rw [mem_filter, mem_fullPlanes, mem_planes, closed_sign, mem_fourSpaces]
  have hf : fair V = 1/8 ↔ (accepted V).card = 8 := by
    rw [fair, div_eq_iff (by norm_num)]
    norm_num
    norm_cast
  constructor
  · rintro ⟨⟨⟨hs,hd,-⟩,ha⟩,he⟩
    exact ⟨by omega,ha,hs,hf.mp he⟩
  · rintro ⟨hd,ha,hs,hc⟩
    exact ⟨⟨⟨hs,by omega,(hf.mpr hc).ge⟩,ha⟩,hf.mpr hc⟩

/-- The full six-label contribution to the codimension-two equality term. -/
theorem six_count : ((fullPlanes 6).filter (fun V => fair V = 1/8)).card = 3840 := by
  rw [six_planes_eq, six_space_count]

end FiniteMath.Boundary.Expansion.Sixth
end
