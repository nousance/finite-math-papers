module

public import Review.CubeSectionProof.SeparatedDigits

@[expose] public section
/-!
# Separated binary digits require many expensive vertices

On fixing the exterior vertices that miss more than d+1 members
of the core, the remaining exponents fit in one short interval.
A carry can reach at most w places above the largest one.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

def digitGap (d : ℕ) := 3*d*(d+2)

namespace Rigidity
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {C S T : Finset V}
  {d : ℕ} {E : Finset ℕ}

lemma outside_bound (G : SimpleGraph V) (C : Finset V) :
    #(outside G C) ≤ 2^#(Cᶜ) := by
  rw [← card_powerset]
  exact card_le_card fun _ hs => mem_powerset.mpr (outside_subset hs)

lemma grouped (hs : S ∈ outside G C)
    (he : S ∩ expensive G C (d+1) = T ∩ expensive G C (d+1)) :
    #(common G C T) ≤ #(common G C S) + #(Cᶜ)*(d+1) := by
  let A := S \ expensive G C (d+1)
  have sub : common G C T ⊆ common G C S ∪ A.biUnion (missed G C) := by
    intro x hx
    obtain ⟨hc,ht⟩ := mem_common.mp hx
    by_cases h : ∀ v ∈ S, G.Adj x v
    · exact mem_union_left _ (mem_common.mpr ⟨hc,h⟩)
    push Not at h
    obtain ⟨v,hv,hn⟩ := h
    refine mem_union_right _ (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨hv,?_⟩,
      mem_missed.mpr ⟨hc,hn⟩⟩)
    intro hh
    have inT : v ∈ T ∩ expensive G C (d+1) := he ▸ mem_inter.mpr ⟨hv,hh⟩
    exact hn (ht _ (mem_inter.mp inT).1)
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  apply card_biUnion_le.trans
  have hb : ∀ v ∈ A, #(missed G C v) ≤ d+1 := by
    intro v hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨outside_subset hs hv,h⟩))
  have ha : #A ≤ #(Cᶜ) :=
    card_le_card fun _ h => outside_subset hs (mem_sdiff.mp h).1
  exact (sum_le_card_nsmul _ _ _ hb).trans (Nat.mul_le_mul_right _ ha)

lemma gap_bound {w d : ℕ} (hw : w ≤ 3*d) :
    w*(d+1)+w ≤ digitGap d := by
  unfold digitGap
  rw [show w*(d+1)+w = w*(d+2) by ring]
  exact Nat.mul_le_mul_right _ hw

theorem many_expensive (hc : G.IsClique (C : Set V)) (hw : #(Cᶜ) ≤ 3*d)
    (he : #(cliques G) = binarySum E) (ha : #E = 2^d)
    (hg : Separated E (digitGap d)) : d ≤ #(expensive G C (d+1)) := by
  rw [core_sum hc] at he
  obtain ⟨r,hr⟩ := Digits.representatives (outside_bound G C) he
  let H := expensive G C (d+1)
  let F := fun i => r i ∩ H
  have against (i) (hi : i ∈ E) (j) (hj : j ∈ E) (hlt : i < j) (eq : F i = F j) :
      False := by
    have h1 := hr i hi
    have h2 := hr j hj
    have h3 := grouped (d := d) h1.1 eq
    have h4 := hg i hi j hj hlt
    have h5 := gap_bound hw
    omega
  have inj : Set.InjOn F E := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (against _ hi _ hj lt heq).elim
    · exact eq
    · exact (against _ hj _ hi gt heq.symm).elim
  have hcard : #E ≤ #(H.powerset) := card_le_card_of_injOn F
    (fun _ _ => mem_powerset.mpr inter_subset_right) inj
  rw [ha,card_powerset] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

end Rigidity
end CliqueCounts
