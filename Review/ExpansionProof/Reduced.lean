module

public import Review.ExpansionProof.ReducedExchange
public import Review.ExpansionProof.ReducedFive
public import Review.ExpansionProof.ReducedLengths
public import Review.ExpansionProof.Tripod

@[expose] public section

/-!
# Four to six free inputs in a reduced sign-spanned core

On at least five free inputs one may arrange for a five-term output.
If any input is missing from that row it occurs in another pivot. A
triple using an outside input overlaps in exactly two positions, and
exchanging on one of them gives a second five-term row. Two five-term
rows reach half, so their six inputs must cover the whole system.
-/

noncomputable section
namespace FiniteMath.Boundary.Core

open Module Finset
open scoped Classical

variable {m k : ℕ} {V : Space m}

namespace Chart

variable (P : Chart V k) (hr : Reduced V) (hs : signSpan V = V)
  (hc : 2 * (accepted V).card = 2 ^ k) (hk : 5 < k)

include hr hs hc hk in
theorem exists_five_pair {p : Fin m} (hp : p ∈ P.pivots)
    (hu : (support (P.form p)).card = 5) :
    ∃ (Q : Chart V k) (a b : Fin m), a ∈ Q.pivots ∧ b ∈ Q.pivots ∧ a ≠ b ∧
      (support (Q.form a)).card = 5 ∧ (support (Q.form b)).card = 5 := by
  obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card
    (show (support (P.form p)).card < (univ : Finset (Fin k)).card by
      rw [hu, card_univ, Fintype.card_fin]; exact hk)
  obtain ⟨q, hq, hqj⟩ := P.exists_pivot (j := j) (hr.1 _)
  have hjq := mem_support.mpr hqj
  have hpq : p ≠ q := fun he => hj (he.symm ▸ hjq)
  rcases P.three_or_five hr hs hc hk.le hq with ht|hf
  · have hter := P.ternary_of_reduced hc.ge hs hr hk.le
    have hi : (support (P.form p) ∩ support (P.form q)).card = 2 := by
      rcases Overlap.five_three (hter p) (hter q)
        (P.aligned hp q (fun R => R.ternary_of_reduced hc.ge hs hr hk.le))
        hu ht (P.pair_lower hc p q) with h|h
      · exact h.1
      have he : support (P.form p) ∩ support (P.form q) = support (P.form q) :=
        eq_of_subset_of_card_le inter_subset_right (by rw [h.1, ht])
      exact False.elim (hj (mem_inter.mp (he.symm ▸ hjq)).1)
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < (support (P.form p) ∩ support (P.form q)).card by
      rw [hi]; decide)
    obtain ⟨hlp, hlq⟩ := mem_inter.mp hl
    obtain ⟨Q, a, ha, hb, hab, h₁, h₂⟩ := P.support_exchange hr hs hc hk.le hp hq hpq hlp hlq
    exact ⟨Q, a, q, ha, hb, hab, h₁.trans hu, by omega⟩
  · exact ⟨P, p, q, hp, hq, hpq, hu, hf⟩

end Chart

namespace Reduced

/-- A triple-only chart also admits a five-term pivot in another chart. -/
theorem exists_five (hr : Reduced V) (P : Chart V k) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ k) (hk : 5 ≤ k) :
    ∃ (Q : Chart V k) (p : Fin m), p ∈ Q.pivots ∧ (support (Q.form p)).card = 5 := by
  by_cases h : ∃ p ∈ P.pivots, (support (P.form p)).card = 5
  · exact ⟨P, h⟩
  apply P.exists_five_of_triples hr hs hc hk
  intro p hp
  exact (P.three_or_five hr hs hc hk hp).resolve_right (fun he => h ⟨p, hp, he⟩)

/-- Every reduced, sign-spanned core at half the pivot bound has between
four and six free inputs. -/
theorem free_bounds (hr : Reduced V) (P : Chart V k) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ k) : 4 ≤ k ∧ k ≤ 6 := by
  refine ⟨four_le P hs hc, ?_⟩
  by_cases hk : 5 < k
  · obtain ⟨Q, p, hp, hu⟩ := hr.exists_five P hs hc hk.le
    obtain ⟨R, a, b, ha, _, hab, h₁, h₂⟩ := Q.exists_five_pair hr hs hc hk hp hu
    obtain ⟨hi, hh⟩ := R.five_pair hr hs hc hk.le ha hab h₁ h₂
    have h := card_union_add_card_inter (support (R.form a)) (support (R.form b))
    rw [R.covers_pair hr hs hc a b hh, card_univ, Fintype.card_fin, hi, h₁, h₂] at h
    omega
  omega

/-- For five free inputs, choose a five-term row. Exactly two contained
triples are needed, and they account for all the remaining pivots. -/
theorem five_chart (hr : Reduced V) (P : Chart V 5) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ 5) :
    m = 8 ∧ ∃ (Q : Chart V 5) (p q r : Fin m),
      p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ Q.pivots = {p, q, r} ∧
      (support (Q.form p)).card = 5 ∧ (support (Q.form q)).card = 3 ∧
      (support (Q.form r)).card = 3 := by
  obtain ⟨Q, p, hp, hu⟩ := hr.exists_five P hs hc le_rfl
  obtain ⟨hm, q, r, hpq, hqr, hpr, he, hq, hr'⟩ := Q.five_input_pivots hr hs hc hp hu
  exact ⟨hm, Q, p, q, r, hpq, hqr, hpr, he, hu, hq, hr'⟩

/-- For six free inputs two five-term pivots overlap on four coordinates.
Every other pivot must succeed on every word accepted by this pair. -/
theorem six_chart (hr : Reduced V) (P : Chart V 6) (hs : signSpan V = V)
    (hc : 2 * (accepted V).card = 2 ^ 6) :
    ∃ (Q : Chart V 6) (p q : Fin m), p ∈ Q.pivots ∧ q ∈ Q.pivots ∧ p ≠ q ∧
      (support (Q.form p)).card = 5 ∧ (support (Q.form q)).card = 5 ∧
      (support (Q.form p) ∩ support (Q.form q)).card = 4 ∧
      Q.inputs = valid (Q.form p) ∩ valid (Q.form q) := by
  obtain ⟨Q, p, hp, hu⟩ := hr.exists_five P hs hc (by decide)
  obtain ⟨R, a, b, ha, hb, hab, h₁, h₂⟩ := Q.exists_five_pair hr hs hc (by decide) hp hu
  obtain ⟨hi, hh⟩ := R.five_pair hr hs hc (by decide) ha hab h₁ h₂
  exact ⟨R, a, b, ha, hb, hab, h₁, h₂, hi, R.inputs_eq_of_half hc
    (subset_inter (R.subset_valid a) (R.subset_valid b)) hh⟩

end Reduced
end FiniteMath.Boundary.Core
end
