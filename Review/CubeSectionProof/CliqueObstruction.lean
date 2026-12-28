module

public import Review.CubeSectionProof.CliqueRigid

@[expose] public section
/-!
# A gap between the smallest two exponents limits the cluster at the top

For union sizes the marginal cost of adding a set is smallest if
all the other sets have already been chosen. In terms of the common
neighbour subsets this is an inclusion of differences.
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

namespace Rigidity
variable {V : Type*} {G : SimpleGraph V} {C W S : Finset V} {E : Finset ℕ}
  {a b c : ℕ}

lemma marginal (G : SimpleGraph V) (C : Finset V) (h : S ⊆ W) (v : V) (hv : v ∈ S) :
    #(common G C (W.erase v)) + #(common G C S) ≤
      #(common G C W) + #(common G C (S.erase v)) := by
  have sub : common G C (W.erase v) \ common G C W ⊆
      common G C (S.erase v) \ common G C S := by
    intro x hx
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨common_anti (erase_subset_erase _ h) hy,fun hs => hn ?_⟩
    refine mem_common.mpr ⟨(mem_common.mp hy).1,?_⟩
    intro y hh
    by_cases he : y = v
    · exact (mem_common.mp hs).2 _ (he.symm ▸ hv)
    · exact (mem_common.mp hy).2 _ (mem_erase.mpr ⟨he,hh⟩)
  have ht := card_le_card sub
  have h1 := common_anti (G := G) (C := C) (erase_subset v W)
  have h2 := common_anti (G := G) (C := C) (erase_subset v S)
  rw [card_sdiff_of_subset h1,card_sdiff_of_subset h2] at ht
  have := card_le_card h1
  have := card_le_card h2
  omega

/-- The d+1 smallest positive costs cannot lie in an interval shorter
than the gap at the largest cost. Costs are #C minus the exponents. -/
theorem few_near_top (eq : W.powerset.image (fun S => #(common G C S)) = E)
    (inj : Set.InjOn (fun S => #(common G C S)) (W.powerset))
    (ha : a ∈ E) (gap : ∀ i ∈ E, i ≠ a → a + (c-b) < i)
    (cap : ∀ i ∈ E, i ≠ #C → i ≤ c) :
    #(E.filter fun i => b ≤ i ∧ i < #C) ≤ #W := by
  let f := fun S => #(common G C S)
  have mem (S) (hs : S ⊆ W) : f S ∈ E :=
    eq ▸ mem_image.mpr ⟨S,mem_powerset.mpr hs,rfl⟩
  have uniq {S T : Finset V} (hs : S ⊆ W) (ht : T ⊆ W) (h : f S = f T) : S = T :=
    inj (mem_powerset.mpr hs) (mem_powerset.mpr ht) h
  have base : f ∅ = #C := by simp [f,common]
  have last : f W = a := by
    obtain ⟨S,hs,h⟩ := mem_image.mp (eq.symm ▸ ha)
    have le := card_le_card (common_anti (G := G) (C := C) (mem_powerset.mp hs))
    change f W ≤ f S at le
    by_contra ne
    have := gap _ (mem W le_rfl) ne
    exact this.not_ge (le.trans (le_trans (le_of_eq h) (Nat.le_add_right _ _)))
  suffices sub : (E.filter fun i => b ≤ i ∧ i < #C) ⊆ W.image (fun v => f {v}) from
    (card_le_card sub).trans card_image_le
  intro j hj
  obtain ⟨hm,hb,hj⟩ := mem_filter.mp hj
  obtain ⟨S,hs,h⟩ := mem_image.mp (eq.symm ▸ hm)
  replace hs := mem_powerset.mp hs
  change f S = j at h
  have ne : S.Nonempty := ne_empty_iff_nonempty.mp fun he =>
    hj.ne (h.symm.trans (he ▸ base))
  obtain ⟨v,hv⟩ := ne
  by_cases hx : S.erase v = ∅
  · exact mem_image.mpr ⟨v,hs hv,by
      have he : S = {v} := by rw [← insert_erase hv,hx]; rfl
      rwa [← he]⟩
  have hl : f (W.erase v) ≠ a := fun hh => notMem_erase _ _
    ((uniq (erase_subset v W) le_rfl (hh.trans last.symm)).symm ▸ hs hv)
  have hu : f (S.erase v) ≠ #C := fun hh =>
    hx (uniq ((erase_subset _ _).trans hs) (empty_subset _) (hh.trans base.symm))
  have lo := gap _ (mem _ (erase_subset v W)) hl
  have hi := cap _ (mem _ ((erase_subset _ _).trans hs)) hu
  have step : f (W.erase v) + f S ≤ f W + f (S.erase v) := marginal G C hs v hv
  omega

lemma core_size [Fintype V] {d : ℕ} (h : #(Cᶜ) = d) : #C = Fintype.card V-d := by
  rw [card_compl] at h
  have := card_le_univ C
  omega

end Rigidity

/-- A sufficient test to rule out *all* simple graphs of the given order. -/
theorem not_spectrum {n d a b c : ℕ} {E : Finset ℕ}
    (big : 2^(n-d) < binarySum E) (size : #E = 2^d)
    (sep : Separated E (digitGap d)) (ha : a ∈ E)
    (gap : ∀ i ∈ E, i ≠ a → a + (c-b) < i)
    (cap : ∀ i ∈ E, i ≠ n-d → i ≤ c)
    (cluster : d < #(E.filter fun i => b ≤ i ∧ i < n-d)) :
    binarySum E ∉ spectrum n := by
  intro h
  obtain ⟨G,he⟩ := mem_spectrum.mp h
  obtain ⟨C,hc,mx⟩ := exists_max_image (cliques G) card (card_pos.mp (pos_cliques G))
  have large : 2^(Fintype.card (Fin n)-d) < #(cliques G) := by simpa [he] using big
  obtain ⟨hd,_,eq,inj⟩ := Rigidity.structure_of_digits (mem_cliques.mp hc) mx large he size sep
  have core : #C = n-d := by simpa using Rigidity.core_size hd
  rw [← core] at cap cluster
  exact cluster.not_ge ((Rigidity.few_near_top eq inj ha gap cap).trans hd.le)

end CliqueCounts
