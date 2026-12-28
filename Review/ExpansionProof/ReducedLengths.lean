module

public import Review.ExpansionProof.ReducedBasic
public import Review.ExpansionProof.Overlap

@[expose] public section

/-!
# Only triples and five-term pivots remain

Align the shared signs in any pair of rows. Seven-term pivots would
force every other pivot to coincide with that row, and a single
seven-term pivot would accept strictly more than half the cube.
-/

noncomputable section
namespace FiniteMath.Boundary.Core.Chart

open Finset
open scoped Classical

variable {m k : ℕ} {V : Space m} (P : Chart V k) (hr : Reduced V)
  (hs : signSpan V = V) (hc : 2 * (accepted V).card = 2 ^ k) (hk : 5 ≤ k)

include hc in
theorem pair_lower (p q : Fin m) :
    2 ^ k ≤ 2 * (valid (P.form p) ∩ valid (P.form q)).card := by
  have hl := card_le_card (subset_inter (P.subset_valid p) (P.subset_valid q))
  rw [P.card_inputs] at hl
  omega

include hr hs hc hk

private theorem possible_lengths {p : Fin m} (hp : p ∈ P.pivots) :
    (support (P.form p)).card = 3 ∨ (support (P.form p)).card = 5 ∨
      (support (P.form p)).card = 7 := by
  have ht := P.ternary_of_reduced hc.ge hs hr hk p
  obtain ⟨a, ha⟩ := Overlap.odd ht ((P.inputs_nonempty hc).mono (P.subset_valid p))
  have hn := P.support_ne_one hr hs hc hk hp
  have hl := card_le_card (P.subset_valid p)
  rw [P.card_inputs] at hl
  have hb := mt (Overlap.long ht) (by omega)
  omega

theorem three_or_five {p : Fin m} (hp : p ∈ P.pivots) :
    (support (P.form p)).card = 3 ∨ (support (P.form p)).card = 5 := by
  rcases P.possible_lengths hr hs hc hk hp with ht|hf|hseven
  · exact Or.inl ht
  · exact Or.inr hf
  have hter := P.ternary_of_reduced hc.ge hs hr hk
  have hsingle : P.pivots = {p} := by
    ext q
    rw [mem_singleton]
    refine ⟨fun hq => ?_, fun h => h.symm ▸ hp⟩
    by_contra h
    have hlt := Overlap.seven_pair (hter p) (hter q)
      (P.aligned hp q (fun Q => Q.ternary_of_reduced hc.ge hs hr hk))
      hseven (P.possible_lengths hr hs hc hk hq)
      (fun he => h (P.eq_of_support hr hs hc hk hp he).symm)
    exact (P.pair_lower hc p q).not_gt hlt
  have he : P.inputs = valid (P.form p) := by
    rw [← P.subsystem_pivots, hsingle, P.subsystem_singleton]
  have h := Overlap.seven (hter p) hseven
  rw [← he, P.card_inputs] at h
  have : 0 < 2 ^ k := by positivity
  omega

theorem five_pair {p q : Fin m} (hp : p ∈ P.pivots) (hpq : p ≠ q)
    (hu : (support (P.form p)).card = 5) (hv : (support (P.form q)).card = 5) :
    (support (P.form p) ∩ support (P.form q)).card = 4 ∧
    2 * (valid (P.form p) ∩ valid (P.form q)).card = 2 ^ k := by
  have ht := P.ternary_of_reduced hc.ge hs hr hk
  exact Overlap.fives (ht p) (ht q)
    (P.aligned hp q (fun Q => Q.ternary_of_reduced hc.ge hs hr hk)) hu hv
    (fun he => hpq (P.eq_of_support hr hs hc hk hp he)) (P.pair_lower hc p q)

end FiniteMath.Boundary.Core.Chart
end
