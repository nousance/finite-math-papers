module

public import Review.BinaryProductProof.LongRange

@[expose] public section

/-!
# Transporting a common row deletion through a closest pair

Deleting the disagreement set leaves at most the singly lifted columns
without mates. For a further deletion on the agreement rows, an original
column without a mate projects injectively to one without a mate there.
The same union of row sets therefore works for every column.
-/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

variable {D : Cut} {S : System} {h t : ℕ}

/-- If the exceptional count is smaller than the number of columns, two
distinct columns agree after the given deletion. -/
theorem exists_mate {u : ℕ} {E : Finset S.I} (few : (lonely S E).card ≤ 2*u)
    (large : u < S.b) :
    ∃ f ∈ S.B, ∃ g ∈ S.B, g ≠ f ∧ restrict Eᶜ g = restrict Eᶜ f := by
  by_contra no
  have sub : S.B ⊆ lonely S E := by
    intro f hf
    refine mem_filter.mpr ⟨hf, fun g hg same => ?_⟩
    by_contra ne
    exact no ⟨f,hf,g,hg,ne,same⟩
  have bound := card_le_card sub
  rw [S.card_b] at bound
  omega

private lemma lonely_cut (D : Cut) : #(lonely D.S D.s) ≤ 2*D.y := by
  have bound : #(lonely D.S D.s) ≤ #(project D.sᶜ D.S.B \ D.X) := by
    apply card_le_card_of_injOn (restrict D.sᶜ)
    · intro f hf
      obtain ⟨hf,unique⟩ := mem_filter.mp hf
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ hf, ?_⟩
      intro paired
      obtain ⟨g,hg,p,hp,eg,ep,ne⟩ :=
        (mem_both (s := D.s) (i := D.i) D.S.signs _).mp paired
      exact ne (congrFun ((unique g hg eg).trans (unique p hp ep).symm) D.i)
    · intro f hf g hg eq
      exact (mem_filter.mp hg).2 f (mem_filter.mp hf).1 eq
  rw [card_sdiff_of_subset D.X_subset, D.c_count, D.x_count, D.c_eq] at bound
  omega

/-- Few single restrictions make the closest-pair deletion sufficient. -/
theorem local_cover (g : Geometry D h) (short : D.y < t) : Covered D.S t := by
  refine ⟨D.s, ?_, (lonely_cut D).trans (by omega)⟩
  rw [D.a₁_count]
  refine (Nat.mul_le_mul_left 2 g.changed).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by have := g.enough; omega)

/-- Reinsert the deleted agreement labels into the original label set. -/
private def combined (D : Cut) (E : Finset D.agree.I) : Finset D.S.I :=
  D.s ∪ E.image (fun i : D.agree.I => i.val)

private lemma same_combined (E : Finset D.agree.I) {f g : D.S.I → ℝ}
    (same : restrict Eᶜ (restrict D.sᶜ f) = restrict Eᶜ (restrict D.sᶜ g)) :
    restrict (combined D E)ᶜ f = restrict (combined D E)ᶜ g := by
  funext i
  have hi := mem_compl.mp i.property
  let j : D.agree.I := ⟨i.val, mem_compl.mpr (fun h => hi (mem_union_left _ h))⟩
  have hj : j ∈ Eᶜ := by
    apply mem_compl.mpr
    exact fun h => hi (mem_union_right _ (mem_image_of_mem (fun i : D.agree.I => i.val) h))
  exact congrFun same ⟨j,hj⟩

private lemma mem_lonely (S : System) (E : Finset S.I) (f : S.I → ℝ) :
    f ∈ lonely S E ↔
      f ∈ S.B ∧ ∀ g ∈ S.B, restrict Eᶜ g = restrict Eᶜ f → g = f := mem_filter

private lemma lonely_combined (D : Cut) (E : Finset D.agree.I) :
    #(lonely D.S (combined D E)) ≤ #(lonely D.agree E) := by
  let R : (D.S.I → ℝ) → (D.agree.I → ℝ) := restrict D.sᶜ
  apply card_le_card_of_injOn R
  · intro f hf
    obtain ⟨hf,unique⟩ := mem_filter.mp hf
    have hm : R f ∈ D.agree.B := mem_image_of_mem (restrict D.sᶜ) hf
    refine (mem_lonely D.agree E (R f)).mpr ⟨hm, ?_⟩
    intro g hg same
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    exact congrArg (restrict D.sᶜ) (unique p hp (same_combined E same))
  · intro f hf g hg eq
    exact (mem_filter.mp hg).2 f (mem_filter.mp hf).1
      (same_combined E (congrArg (restrict Eᶜ) eq))

/-- A deletion two levels down and the original closest-pair mask
together meet the current common deletion budget. -/
theorem lift_cover (v : Active h t) (loss : D.a₁ ≤ 3*2^(t-3))
    (E : Finset D.agree.I) (small : E.card ≤ 2^(t-2))
    (few : (lonely D.agree E).card ≤ 2*(t-2-1)) : Covered D.S t := by
  refine ⟨combined D E, ?_, (lonely_combined D E).trans (few.trans (by omega))⟩
  unfold combined
  refine (card_union_le _ _).trans ((Nat.add_le_add le_rfl (card_image_le.trans small)).trans ?_)
  have min := v.min
  have two : 2^(t-2) = 2^(t-3)*2 := by rw [← pow_succ, show t-3+1 = t-2 by omega]
  have eight : 2^t = 2^(t-3)*8 := by
    rw [← show (2:ℕ)^3 = 8 by decide, ← pow_add, show t-3+3 = t by omega]
  rw [D.a₁_count]
  omega

end SignProjection.Length
end
