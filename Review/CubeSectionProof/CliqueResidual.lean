module

public import Review.CubeSectionProof.CliqueStars

@[expose] public section
/-!
# Control the unrestricted vertices in each deletion
-/
noncomputable section
namespace CliqueCounts.Deletion
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v : V}

lemma residual_sub (h : support G S = S) (hv : v ∈ S) :
    rest G S v ⊆ support G (S.erase v) := by
  intro x hx
  obtain ⟨he,hn⟩ := mem_sdiff.mp hx
  have hs : x ∈ support G S := h.symm ▸ erase_subset v S he
  obtain ⟨y,hy⟩ := (mem_filter.mp hs).2
  have hnv : y ≠ v := by rintro rfl; exact hn (flip (support_sub hs) hy)
  have hh := mem_conflicts.mp hy
  exact mem_filter.mpr ⟨he,⟨y,mem_conflicts.mpr ⟨mem_erase.mpr ⟨hnv,hh.1⟩,hh.2⟩⟩⟩

theorem residual_free {d : ℕ} (h : support G S = S) (hv : v ∈ S)
    (hd : Degree G S d) (hm : #(conflicts G S v) = d) :
    #(rest G S v) - #(support G (rest G S v)) ≤ d*(d-1) := by
  let J := rest G S v
  let N := conflicts G S v
  let L := fun y => (conflicts G S y).erase v
  have hL : ∀ y ∈ N, #(L y) ≤ d-1 := by
    intro y hy
    have e := card_erase_add_one (flip hv hy)
    have := hd y (mem_conflicts.mp hy).1
    unfold L
    omega
  have sub : J \ support G J ⊆ N.biUnion L := by
    intro x hx
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy⟩ := (mem_filter.mp (residual_sub h hv hi)).2
    obtain ⟨he,hne,ha⟩ := mem_conflicts.mp hy
    have hN : y ∈ N := by
      by_contra h'
      exact hn (mem_filter.mpr ⟨hi,⟨y,mem_conflicts.mpr
        ⟨mem_sdiff.mpr ⟨he,h'⟩,hne,ha⟩⟩⟩)
    refine mem_biUnion.mpr ⟨y,hN,mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hi).1).1,?_⟩⟩
    exact mem_conflicts.mpr ⟨rest_sub hi,hne.symm,fun h => ha h.symm⟩
  have le := (card_le_card sub).trans (card_biUnion_le_card_mul N L (d-1) hL)
  rw [card_sdiff_of_subset support_sub,show #N = d from hm] at le
  exact le

lemma remove_le (hv : v ∈ S) :
    num G (S.erase v) ≤ 2^#(conflicts G S v) * num G (rest G S v) := by
  have he := rest_size (G := G) hv
  have hh := card_erase_add_one hv
  have z := (restriction G (show rest G S v ⊆ S.erase v from sdiff_subset)).1
  rwa [show #(S.erase v)-#(rest G S v) = #(conflicts G S v) by omega] at z

end CliqueCounts.Deletion
