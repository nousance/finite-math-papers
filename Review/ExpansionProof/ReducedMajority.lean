module

public import Review.ExpansionProof.ReducedBasic
public import Review.ExpansionProof.OverlapDefs

@[expose] public section

/-!
# A five-term form and contained triples

On a successful assignment of five signs there is a unique set of three
majority contributions. A triple fails precisely when supported on that
set. Distinct pivots therefore remove disjoint sets of assignments.
-/

noncomputable section
namespace FiniteMath.Boundary.Core

open Finset
open scoped Classical

namespace Overlap

/-- An orientation of the larger support also orients a contained form. -/
theorem oriented_subset {k : ℕ} {f g : Form k} {b : Fin k → Bool}
    (ho : Oriented f b true) (ha : Aligned f g) (hs : support g ⊆ support f) :
    ∃ e, Oriented g b e := by
  obtain ⟨e, he⟩ := ha
  refine ⟨e, fun j hj => ?_⟩
  rw [he j (mem_support.mp (hs hj)) (mem_support.mp hj), ← mul_assoc, sign_mul_self]
  exact ho j (hs hj)

/-- A rejected triple on a successful five-form is determined by the
five-form's orientation and the word alone. -/
theorem failing_triple {f g : Form 5} {b x : Fin 5 → Bool} {e : Bool}
    (hf : Oriented f b true) (hg : Oriented g b e)
    (hu : support f = univ) (ht : (support g).card = 3)
    (hx : x ∈ valid f \ valid g) :
    support g = if (hits b x univ).card = 3 then hits b x univ else (hits b x univ)ᶜ := by
  let A := hits b x univ
  let B := support g
  have hgood := (valid_iff hf x).mp (mem_sdiff.mp hx).1
  have hbad := mt (valid_iff hg x).mpr (mem_sdiff.mp hx).2
  have hi : hits b x (support g) = A ∩ B := by
    ext j
    simp [hits, A, B, and_comm]
  rw [hu, card_univ, Fintype.card_fin] at hgood
  rw [ht, hi] at hbad
  change good 5 A.card at hgood
  change B.card = 3 at ht
  unfold good at hgood hbad
  have hsum := card_union_add_card_inter A B
  have hle := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at hle
  have hinter : (A ∩ B).card ≤ A.card := card_le_card inter_subset_left
  change B = if A.card = 3 then A else Aᶜ
  split
  · have he : (A ∩ B).card = 3 := by omega
    exact (eq_of_subset_of_card_le inter_subset_right (by omega : B.card ≤ (A ∩ B).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_left (by omega))
  · apply eq_of_subset_of_card_le
    · rw [subset_compl_iff_disjoint_left, disjoint_iff_inter_eq_empty, ← card_eq_zero]
      omega
    rw [card_compl, Fintype.card_fin]
    omega

end Overlap

namespace Chart

variable {m : ℕ} {V : Space m} (P : Chart V 5)
  (hr : Reduced V) (hs : signSpan V = V) (hc : 2 * (accepted V).card = 2 ^ 5)
  {p : Fin m} (hp : p ∈ P.pivots) (hu : (support (P.form p)).card = 5)

include hr hs hc hp hu in
theorem triple_of_five {q : Fin m} (hq : q ∈ P.pivots.erase p) :
    (support (P.form q)).card = 3 := by
  obtain ⟨hqp, hq'⟩ := mem_erase.mp hq
  have hn := P.support_ne_one hr hs hc le_rfl hq'
  obtain ⟨t, ht⟩ := Overlap.odd (P.ternary_of_reduced hc.ge hs hr le_rfl q)
    ((P.inputs_nonempty hc).mono (P.subset_valid q))
  have hle := card_le_univ (support (P.form q))
  rw [Fintype.card_fin] at hle
  by_contra h
  apply hqp
  symm
  apply P.eq_of_support hr hs hc le_rfl hp
  exact (eq_univ_of_card _ (by rwa [Fintype.card_fin])).trans
    (eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)).symm

include hr hs hc hp hu in
theorem removed_disjoint :
    (↑(P.pivots.erase p) : Set (Fin m)).PairwiseDisjoint
      (fun q => valid (P.form p) \ valid (P.form q)) := by
  have hf := P.ternary_of_reduced hc.ge hs hr le_rfl p
  obtain ⟨b, -, hb, -⟩ := Overlap.orient_pair hf hf (Overlap.aligned_self _)
  have hfull : support (P.form p) = univ := eq_univ_of_card _ (by rwa [Fintype.card_fin])
  have he (q : Fin m) (hq : q ∈ P.pivots.erase p) (x)
      (hx : x ∈ valid (P.form p) \ valid (P.form q)) :
      support (P.form q) =
        if (Overlap.hits b x univ).card = 3 then Overlap.hits b x univ
        else (Overlap.hits b x univ)ᶜ := by
    obtain ⟨e, ho⟩ := Overlap.oriented_subset hb
      (P.aligned hp q (fun Q => Q.ternary_of_reduced hc.ge hs hr le_rfl))
      (by rw [hfull]; exact subset_univ _)
    exact Overlap.failing_triple hb ho hfull (P.triple_of_five hr hs hc hp hu hq) hx
  intro q hq r hr' hne
  apply disjoint_left.mpr
  intro x hx hy
  exact hne (P.eq_of_support hr hs hc le_rfl (mem_erase.mp hq).2
    ((he q hq x hx).trans (he r hr' x hy).symm))

include hr hs hc hp hu in
/-- Decompose the loss from the five-form into disjoint contributions. -/
theorem removed_card :
    (valid (P.form p)).card - P.inputs.card =
      ∑ q ∈ P.pivots.erase p, (valid (P.form p) \ valid (P.form q)).card := by
  rw [← card_sdiff_of_subset (P.subset_valid p),
    ← card_biUnion (P.removed_disjoint hr hs hc hp hu)]
  apply congrArg Finset.card
  ext x
  rw [mem_sdiff, ← P.subsystem_pivots, P.mem_subsystem, mem_biUnion]
  constructor
  · rintro ⟨hx, hn⟩
    push Not at hn
    obtain ⟨q, hq, hq'⟩ := hn
    exact ⟨q, mem_erase.mpr ⟨fun he => hq' (he.symm ▸ hx), hq⟩, mem_sdiff.mpr ⟨hx, hq'⟩⟩
  · rintro ⟨q, hq, hx⟩
    obtain ⟨hp', hq'⟩ := mem_sdiff.mp hx
    exact ⟨hp', fun h => hq' (h q (mem_erase.mp hq).2)⟩

end Chart
end FiniteMath.Boundary.Core
end
