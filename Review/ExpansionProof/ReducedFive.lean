module

public import Review.ExpansionProof.ReducedMajority
public import Review.ExpansionProof.OverlapSingle

@[expose] public section

/-!
# Exactly two additional outputs on five free inputs

The five-term pivot alone accepts twenty words. Each triple removes two
words, and their removed pairs are disjoint. Sixteen surviving words
therefore require exactly two triples.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Chart

open Finset
open scoped Classical

variable {m : ℕ} {V : Space m} (P : Chart V 5)
  (hr : Reduced V) (hs : signSpan V = V) (hc : 2 * (accepted V).card = 2 ^ 5)
  {p : Fin m} (hp : p ∈ P.pivots) (hu : (support (P.form p)).card = 5)

include hr hs hc hp hu in
theorem two_triples : (P.pivots.erase p).card = 2 := by
  have hf := P.ternary_of_reduced hc.ge hs hr le_rfl p
  have hfive := Overlap.five hf hu
  have hremoved (q : Fin m) (hq : q ∈ P.pivots.erase p) :
      (valid (P.form p) \ valid (P.form q)).card = 2 := by
    have ht := P.triple_of_five hr hs hc hp hu hq
    have hi : (support (P.form p) ∩ support (P.form q)).card = 3 := by
      rw [eq_univ_of_card _ (show (support (P.form p)).card = Fintype.card (Fin 5) by
        rwa [Fintype.card_fin]), univ_inter, ht]
    have hcount := Overlap.pair_eq hf (P.ternary_of_reduced hc.ge hs hr le_rfl q)
      (P.aligned hp q (fun Q => Q.ternary_of_reduced hc.ge hs hr le_rfl))
      hu ht hi (a := 9) (b := 16) (by decide +kernel)
    have hsum := card_sdiff_add_card_inter (valid (P.form p)) (valid (P.form q))
    omega
  have h := P.removed_card hr hs hc hp hu
  rw [sum_const_nat hremoved, P.card_inputs] at h
  omega

include hr hs hc hp hu in
theorem five_input_pivots :
    m = 8 ∧ ∃ (q r : Fin m), p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ P.pivots = {p, q, r} ∧
      (support (P.form q)).card = 3 ∧ (support (P.form r)).card = 3 := by
  have htwo := P.two_triples hr hs hc hp hu
  have hcard := card_erase_add_one hp
  rw [P.card_pivots] at hcard
  obtain ⟨q, r, hqr, he⟩ := card_eq_two.mp htwo
  have hq : q ∈ P.pivots.erase p := by simp [he]
  have hr' : r ∈ P.pivots.erase p := by simp [he]
  refine ⟨by omega, q, r, (mem_erase.mp hq).1.symm, hqr, (mem_erase.mp hr').1.symm,
    ?_, P.triple_of_five hr hs hc hp hu hq, P.triple_of_five hr hs hc hp hu hr'⟩
  rw [← he, insert_erase hp]

end FiniteMath.Boundary.Core.Chart
end
