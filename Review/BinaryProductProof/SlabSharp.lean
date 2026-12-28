module

public import Review.BinaryProductProof.SlabBound
public import Review.BinaryProductProof.SlabFace

@[expose] public section

/-!
# The two-level product and its equality conditions

On each paired direction the larger face controls the full product.
Equality leaves no unpaired direction and forces equal numbers of rows
on the two sides. With no pair, the extra constant column gives strict
inequality.
-/

noncomputable section
namespace SignProjection.Slab

open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]
    {M : Matrix I J ℝ} {P : Finset J} {d l : ℕ}

/-- Restricting to a larger side preserves both size tests. -/
lemma Table.side (T : Table M P d)
    (test : Eligible d l (Fintype.card I) (Fintype.card J + P.card))
    {j : J} (hj : j ∈ P) (b : Bool)
    (large : Fintype.card I ≤ 2 * Fintype.card (Side M j b)) :
    Fintype.card (Side M j b) * Fintype.card J ≤ value d l := by
  have rows : Reduced (face M j b).row := by
    constructor
    · intro x y e
      exact Subtype.ext (T.rows (funext e))
    · intro x y neg
      have e : M x.val j = -M y.val j := neg j
      rw [y.property.trans x.property.symm] at e
      exact (T.signs _ _).ne_neg e
  refine bound (M := face M j b) (fun x k => T.signs x.val k) rows
    (T.projected hj b) (T.faces j hj b).le ⟨test.1, ?_⟩
  rcases test.2 with zero | ⟨rows,cols⟩
  · exact Or.inl zero
  · have := card_le_univ P
    exact Or.inr ⟨rows.trans_le large, by omega⟩

/-- Equality in the product estimate makes both size comparisons equalities. -/
private lemma tight_product {a b x y c : ℕ} (pa : 0 < a) (pb : 0 < b)
    (le_x : a ≤ x) (le_y : b ≤ y) (cap : x*y ≤ c) :
    a*b ≤ c ∧ (a*b = c → a = x ∧ b = y) := by
  refine ⟨(Nat.mul_le_mul le_x le_y).trans cap, fun eq => ?_⟩
  have h := cap.trans_eq eq.symm
  exact ⟨le_x.antisymm (Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ le_y).trans h) pb),
    le_y.antisymm (Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ le_x).trans h) pa)⟩

/-- The product at sign level l controls the vertex-facet product,
with equality only for paired, balanced directions. -/
theorem Table.sharp (T : Table M P d)
    (test : Eligible d l (Fintype.card I) (Fintype.card J + P.card)) :
    Fintype.card I * (Fintype.card J + P.card) ≤ 4 * value d l ∧
    (Fintype.card I * (Fintype.card J + P.card) = 4 * value d l →
      P = univ ∧ ∀ j, 2 * Fintype.card (Side M j false) = Fintype.card I) := by
  have pos : 0 < Fintype.card I := by
    have h := (augment M).rank_le_card_height
    rw [T.rank] at h
    omega
  rcases P.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
  · rw [card_empty, Nat.add_zero] at test ⊢
    obtain ⟨cap,le⟩ := T.alone test
    rw [Nat.mul_add,Nat.mul_one] at cap
    exact ⟨by omega, fun eq => by omega⟩
  have pairs := card_pos.mpr (show P.Nonempty from ⟨j,hj⟩)
  have cols := card_le_univ P
  have one (i : J) (hi : i ∈ P) :
      Fintype.card I * (Fintype.card J + P.card) ≤ 4 * value d l ∧
      (Fintype.card I * (Fintype.card J + P.card) = 4 * value d l →
        P = univ ∧ 2 * Fintype.card (Side M i false) = Fintype.card I) := by
    have total := side_total M T.signs i
    obtain ⟨b,large⟩ : ∃ b : Bool, Fintype.card I ≤ 2 * Fintype.card (Side M i b) := by
      by_cases h : Fintype.card I ≤ 2 * Fintype.card (Side M i false)
      · exact ⟨false,h⟩
      · exact ⟨true,by omega⟩
    have cap : (2 * Fintype.card (Side M i b)) * (2 * Fintype.card J) ≤ 4 * value d l := by
      convert Nat.mul_le_mul_left 4 (T.side test hi b large) using 1
      ring
    have bound := tight_product pos (by omega : 0 < Fintype.card J + P.card) large
      (by omega) cap
    refine ⟨bound.1, fun eq => ?_⟩
    obtain ⟨rows,facets⟩ := bound.2 eq
    refine ⟨eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega), ?_⟩
    cases b <;> omega
  refine ⟨(one j hj).1, fun eq => ?_⟩
  have full := ((one j hj).2 eq).1
  exact ⟨full, fun i => ((one i (by rw [full]; exact mem_univ i)).2 eq).2⟩

end SignProjection.Slab
end
