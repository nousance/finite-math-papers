module

public import Review.ExpansionProof.LinkRankDefs
public import Review.ExpansionProof.Overlap

@[expose] public section

/-! # Sign counts in rank four after removing signed copies -/

noncomputable section
namespace FiniteMath.Boundary.Links.Fiber

open Finset Module Expansion
open scoped Classical Matrix

open Core

variable {m : ℕ} {V : Core.Space m}

/-- A strict majority makes every chart ternary. Pivot exchange then
aligns all common coefficients up to a single sign. Equal supports would
therefore describe equal or opposite coordinate functions. -/
private theorem pivot_unique (P : Chart V 4) (hn : Lift.NoCopies V)
    (hm : 2^4 < 2 * (accepted V).card) {p q : Fin m} (hp : p ∈ P.pivots)
    (he : support (P.form p) = support (P.form q)) : p = q := by
  obtain ⟨b, hb⟩ := P.aligned hp q (fun Q => Q.ternary_of_strict hm)
  have hcoeff (j : Fin 4) : coeff (P.form q) j = sign b * coeff (P.form p) j := by
    by_cases hj : j ∈ support (P.form p)
    · exact hb j (mem_support.mp hj) (mem_support.mp (he ▸ hj))
    have hj' : j ∉ support (P.form q) := he ▸ hj
    simp only [mem_support, not_not] at hj hj'
    rw [hj, hj', mul_zero]
  have hform (y : Fin 4 → ℝ) : P.form q y = sign b * P.form p y := by
    rw [form_sum, form_sum (P.form p), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change y j * coeff (P.form q) j = sign b * (y j * coeff (P.form p) j)
    rw [hcoeff, mul_left_comm]
  symm
  refine hn q p ⟨b, fun x hx => ?_⟩
  simpa only [P.form_apply, LinearEquiv.symm_apply_apply] using hform (P.read ⟨x, hx⟩)

/-- A successful ternary form on four inputs has odd support. A singleton
support is already represented by one of the four free coordinates. -/
private theorem pivot_three (P : Chart V 4) (hn : Lift.NoCopies V)
    (hm : 2^4 < 2 * (accepted V).card) {p : Fin m} (hp : p ∈ P.pivots) :
    (support (P.form p)).card = 3 := by
  have hne : P.inputs.Nonempty := by rw [← card_pos, P.card_inputs]; omega
  obtain ⟨t, ht⟩ := Overlap.odd (P.ternary_of_strict hm p) (hne.mono (P.subset_valid p))
  have hle : (support (P.form p)).card ≤ 4 := by simpa using card_le_univ (support (P.form p))
  have h1 : (support (P.form p)).card ≠ 1 := by
    intro h
    obtain ⟨j, hj⟩ := card_eq_one.mp h
    apply P.mem_pivots.mp hp j
    symm
    apply pivot_unique P hn hm hp
    ext i
    simp [hj, P.coeff_idx, eq_comm]
  omega

private theorem triple_inter {s t : Finset (Fin 4)} (hs : s.card = 3) (ht : t.card = 3)
    (hne : s ≠ t) : (s ∩ t).card = 2 := by
  have hle : (s ∪ t).card ≤ 4 := by simpa using card_le_univ (s ∪ t)
  have he := card_union_add_card_inter s t
  have hlt : (s ∩ t).card < 3 := by
    by_contra! h
    exact hne ((eq_of_subset_of_card_le inter_subset_left (hs.le.trans h)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (ht.le.trans h)))
  omega

/-- One triple permits twelve sign words. Two distinct triples have
two common inputs, so their joint success set has size ten. -/
private theorem shape_distinct (hd : finrank ℝ V = 4) (hn : Lift.NoCopies V) (ht : 5 ≤ m) :
    (accepted V).card ≤ 12 ∧ (6 ≤ m → (accepted V).card ≤ 10) := by
  by_cases hm : 2^4 < 2 * (accepted V).card
  · obtain ⟨P⟩ : Nonempty (Chart V 4) := hd ▸ exists_chart V
    constructor
    · obtain ⟨p, hp⟩ := card_pos.mp (show 0 < P.pivots.card by rw [P.card_pivots]; omega)
      have h := Overlap.triple (P.ternary_of_strict hm p) (pivot_three P hn hm hp)
      have hl := card_le_card (P.subset_valid p)
      rw [P.card_inputs] at hl
      omega
    · intro h6
      obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp
        (show 1 < P.pivots.card by rw [P.card_pivots]; omega)
      have hs := pivot_three P hn hm hp
      have hu := pivot_three P hn hm hq
      have hi := triple_inter hs hu (fun h => hpq (pivot_unique P hn hm hp h))
      have h := Overlap.triples_two (P.ternary_of_strict hm p) (P.ternary_of_strict hm q)
        (P.aligned hp q (fun Q => Q.ternary_of_strict hm)) hs hu hi
      have hl := card_le_card (subset_inter (P.subset_valid p) (P.subset_valid q))
      rw [P.card_inputs] at hl
      omega
  · omega

/-- In dimension four, five coordinate classes up to sign allow at most
twelve signs. Six or more classes allow at most ten. Projection to one
representative per class preserves dimension and sign count. -/
theorem shape_bound (hd : finrank ℝ V = 4) (ht : 5 ≤ Lift.numClasses V) :
    (accepted V).card ≤ 12 ∧ (6 ≤ Lift.numClasses V → (accepted V).card ≤ 10) := by
  have hle := Lift.le_system V rfl
  have h := shape_distinct ((Lift.dim_forget _ V hle).trans hd) (Lift.noCopies_forget V rfl) ht
  rwa [Lift.card_forget _ V hle] at h

end FiniteMath.Boundary.Links.Fiber
end
