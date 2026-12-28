module

public import Review.ExpansionProof.OverlapSingle

@[expose] public section

/-! # Pairs of pivots at half the cube -/

noncomputable section
namespace FiniteMath.Boundary.Core.Overlap

open Finset

variable {k : ℕ} {f g : Form k}

private theorem inter_lt {S T : Finset (Fin k)} (hle : T.card ≤ S.card) (hne : S ≠ T) :
    (S ∩ T).card < S.card := by
  by_contra! h
  exact hne ((eq_of_subset_of_card_le inter_subset_left h).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (hle.trans h)))

variable (hf : ∀ j, ternary (coeff f j)) (hg : ∀ j, ternary (coeff g j)) (ha : Aligned f g)

include hf hg ha

/-- Every pair involving a seven-form with distinct supports falls
strictly below the cutoff. -/
theorem seven_pair (hu : (support f).card = 7)
    (hv : (support g).card = 3 ∨ (support g).card = 5 ∨ (support g).card = 7)
    (hne : support f ≠ support g) :
    2 * (valid f ∩ valid g).card < 2^k := by
  have check : ∀ v h : Fin 8, (v.val = 3 ∨ v.val = 5 ∨ v.val = 7) →
      h.val ≤ v.val → h.val < 7 → 2 * joint 7 v h < 2^(7+v.val-h.val) := by decide +kernel
  have hs := inter_lt (by omega) hne
  have ht : (support f ∩ support g).card ≤ (support g).card := card_le_card inter_subset_right
  by_contra! hc
  exact (not_lt.mpr (half_bound hf hg ha hu rfl rfl hc))
    (check ⟨(support g).card, by omega⟩
      ⟨(support f ∩ support g).card, by omega⟩ hv ht (show (support f ∩ support g).card < 7 by omega))

theorem fives (hu : (support f).card = 5) (hv : (support g).card = 5)
    (hne : support f ≠ support g) (hc : 2^k ≤ 2 * (valid f ∩ valid g).card) :
    (support f ∩ support g).card = 4 ∧ 2 * (valid f ∩ valid g).card = 2^k := by
  have check : ∀ h : Fin 5, 2^(5+5-h.val) ≤ 2 * joint 5 5 h → h.val = 4 := by decide +kernel
  have hs := inter_lt (by omega) hne
  have hh : (support f ∩ support g).card = 4 :=
    check ⟨(support f ∩ support g).card, by omega⟩ (half_bound hf hg ha hu hv rfl hc)
  refine ⟨hh, ?_⟩
  simpa only [one_mul] using pair_eq hf hg ha hu hv hh (a := 1) (b := 2) (by decide +kernel)

theorem five_three (hu : (support f).card = 5) (hv : (support g).card = 3)
    (hc : 2^k ≤ 2 * (valid f ∩ valid g).card) :
    ((support f ∩ support g).card = 2 ∧ 2 * (valid f ∩ valid g).card = 2^k) ∨
    ((support f ∩ support g).card = 3 ∧ 16 * (valid f ∩ valid g).card = 9 * 2^k) := by
  have check : ∀ h : Fin 4, 2^(5+3-h.val) ≤ 2 * joint 5 3 h → h.val = 2 ∨ h.val = 3 := by
    decide +kernel
  have ht : (support f ∩ support g).card ≤ (support g).card := card_le_card inter_subset_right
  have hh : (support f ∩ support g).card = 2 ∨ (support f ∩ support g).card = 3 :=
    check ⟨(support f ∩ support g).card, by omega⟩ (half_bound hf hg ha hu hv rfl hc)
  rcases hh with hh|hh
  · left
    refine ⟨hh, ?_⟩
    simpa only [one_mul] using pair_eq hf hg ha hu hv hh (a := 1) (b := 2) (by decide +kernel)
  · exact Or.inr ⟨hh, pair_eq hf hg ha hu hv hh (by decide +kernel)⟩

theorem triples_le_one (hu : (support f).card = 3) (hv : (support g).card = 3)
    (hh : (support f ∩ support g).card ≤ 1) :
    16 * (valid f ∩ valid g).card = 9 * 2^k := by
  have h : (support f ∩ support g).card = 0 ∨ (support f ∩ support g).card = 1 := by omega
  rcases h with h|h <;> exact pair_eq hf hg ha hu hv h (by decide +kernel)

theorem triples_two (hu : (support f).card = 3) (hv : (support g).card = 3)
    (hh : (support f ∩ support g).card = 2) :
    8 * (valid f ∩ valid g).card = 5 * 2^k :=
  pair_eq hf hg ha hu hv hh (by decide +kernel)

theorem triples_strict (hu : (support f).card = 3) (hv : (support g).card = 3)
    (hne : support f ≠ support g) : 2^k < 2 * (valid f ∩ valid g).card := by
  have hs := inter_lt (by omega) hne
  have hp : 0 < (2:ℕ)^k := by positivity
  by_cases hh : (support f ∩ support g).card ≤ 1
  · have := triples_le_one hf hg ha hu hv hh
    omega
  · have := triples_two hf hg ha hu hv (by omega)
    omega

end FiniteMath.Boundary.Core.Overlap
end
