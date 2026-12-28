module

public import Review.CubeSectionProof.CliqueGrouped

@[expose] public section
/-!
# A binary signature forcing a bipartite complement

A count strictly above 2^(n-d) with 2^d well separated digits
forces exactly d vertices outside a largest clique. Both parts
are complete and every exterior choice gives a distinct exponent.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

namespace Rigidity
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {C : Finset V} {d : ℕ} {E : Finset ℕ}

lemma retained_sum (hc : G.IsClique (C : Set V))
    (mx : ∀ S ∈ cliques G, #S ≤ #C)
    (H : Finset V) (sub : H ⊆ Cᶜ) :
    2 * (∑ S ∈ outside G C with avoids H S, 2 ^ #(common G C S)) ≤
      2^(Fintype.card V-#H)+2^#C := by
  let A := (outside G C).filter (avoids H)
  let f := fun S => (2:ℕ)^#(common G C S)
  have hem : ∅ ∈ A := by simp [A,avoids,mem_outside]
  have hsize : #A ≤ 2^#(Cᶜ \ H) := by
    rw [← card_powerset]
    apply card_le_card
    intro S hs
    obtain ⟨hs,hd⟩ := mem_filter.mp hs
    exact mem_powerset.mpr fun _ hi => mem_sdiff.mpr ⟨outside_subset hs hi,disjoint_left.mp hd hi⟩
  have hp : #A * 2^#C ≤ 2^(Fintype.card V-#H) := by
    apply (Nat.mul_le_mul_right _ hsize).trans
    rw [← pow_add,card_sdiff_of_subset sub]
    have hh := card_le_card sub
    have h := card_le_univ C
    rw [card_compl] at *
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : 2 * (∑ S ∈ A.erase ∅, f S) ≤ #(A.erase ∅) * 2^#C := by
    rw [mul_sum]
    refine sum_le_card_nsmul _ _ _ ?_
    intro S hs
    obtain ⟨hne,hS⟩ := mem_erase.mp hs
    have h := common_max hc mx (mem_filter.mp hS).1
    have hpos := card_pos.mpr (ne_empty_iff_nonempty.mp hne)
    unfold f
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht := Nat.mul_le_mul_right (2^#C) (card_erase_add_one hem).le
  rw [Nat.add_mul,one_mul] at ht
  change 2 * (∑ S ∈ A, f S) ≤ _
  rw [← add_sum_erase _ _ hem]
  have h0 : f ∅ = 2^#C := by simp [f,common]
  omega

theorem full_exterior (hc : G.IsClique (C : Set V)) (mx : ∀ S ∈ cliques G, #S ≤ #C)
    (big : 2^(Fintype.card V-d) < #(cliques G))
    (hh : d ≤ #(expensive G C (d+1))) : #(Cᶜ) = d := by
  let H := expensive G C (d+1)
  have hd : #H = d := le_antisymm (few_expensive hc big) hh
  have hsub : H ⊆ Cᶜ := filter_subset _ _
  have hle := card_le_card hsub
  apply le_antisymm _ (hd ▸ hle)
  by_contra! h
  rw [card_compl] at h
  have fit : d+1 ≤ Fintype.card V := by omega
  have hm : 2 * 2^#C ≤ 2^(Fintype.card V-d) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl := retained_sum hc mx H hsub
  rw [hd] at hl
  have he : 2 * (#(cliques G) -
      ∑ S ∈ outside G C with avoids H S, 2 ^ #(common G C S)) ≤ 2^(Fintype.card V-(d+1)) :=
    (expensive_preserves hc (d+1) fit).1
  have hp : 2^(Fintype.card V-d) = 2^(Fintype.card V-(d+1))*2 := by
    rw [← pow_succ,show Fintype.card V-(d+1)+1 = Fintype.card V-d by omega]
  omega

theorem structure_of_digits (hc : G.IsClique (C : Set V)) (mx : ∀ S ∈ cliques G, #S ≤ #C)
    (big : 2^(Fintype.card V-d) < #(cliques G)) (he : #(cliques G) = binarySum E)
    (ha : #E = 2^d) (hg : Separated E (digitGap d)) :
    #(Cᶜ) = d ∧ outside G C = (Cᶜ).powerset ∧
      (Cᶜ).powerset.image (fun S => #(common G C S)) = E ∧
      Set.InjOn (fun S => #(common G C S)) ((Cᶜ).powerset) := by
  have hw := small_exterior hc mx big
  have hd := full_exterior hc mx big (many_expensive hc hw he ha hg)
  have size : 2^#(Cᶜ) = #E := by rw [hd,ha]
  have bound := outside_bound G C
  rw [core_sum hc] at he
  have gap : #(Cᶜ) ≤ digitGap d := by have := gap_bound hw; omega
  obtain ⟨eq,inj⟩ := Digits.exact_image bound (bound.trans size.le) gap he hg
  have full : outside G C = (Cᶜ).powerset := by
    apply eq_of_subset_of_card_le (fun _ h => mem_powerset.mpr (outside_subset h))
    rw [card_powerset,size,← eq]
    exact card_image_le
  rw [full] at eq inj
  exact ⟨hd,full,eq,inj⟩

end Rigidity
end CliqueCounts
