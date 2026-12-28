module

public import Review.BinaryProductProof.SplitFibre

@[expose] public section

/-!
# Rigidity from one dense fibre

On each fibre the retained rows contribute a constant to every row
form. A single rich fibre therefore determines the linear part on the
whole complementary cube. When a chosen coordinate varies in a fibre,
both signs occur and the constant term there must vanish.
-/

noncomputable section
namespace SignProjection.Split

open Finset Length
open scoped Classical

variable {S T : System} {p : Trace S T}

/-- Every row is constant on each fibre or has the signed differences
of one fixed complementary row throughout the system. -/
theorem forms (E : Basis p) {c : T.B} (r : Rich E c) (i : S.I) :
    Flat p i ∨ ∃ (j : E.U) (s : ℝ), IsSign s ∧ Oriented p i j.val s := by
  have mem : rowEval S.B i ∈ SignProjection.rows S.B := mem_image_of_mem _ (mem_univ i)
  obtain ⟨F,g,hg,eq⟩ := E.represent mem
  change ∀ f : S.B, f.val i = F (rowEval E.U f) + g f at eq
  by_cases zero : F = 0
  · left
    intro f f' same
    rw [eq,eq,zero,p.constant hg same]
    rfl
  obtain ⟨a,ha⟩ := p.onto c
  have ok : ∀ v ∈ fibre E c, IsSign (F v + g a) := by
    intro v hv
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
    have same : p.col f = p.col a := (mem_filter.mp hf).2.trans ha.symm
    rw [← p.constant hg same,← eq]
    exact S.signs _ f.property i
  obtain ⟨_,j,s,sg,form⟩ := rigid (fibre_in E c) r F (g a) ok zero
  refine .inr ⟨j,s,sg,fun f f' same => ?_⟩
  rw [eq f,eq f',form,form,p.constant hg same,add_sub_add_right_eq_sub,mul_sub]
  rfl

/-- On any fibre where the coordinate changes, an oriented row equals
the signed coordinate pointwise. -/
theorem read (E : Basis p) {i : S.I} {j : E.U} {s : ℝ} (sg : IsSign s)
    (o : Oriented p i j.val s) {f : S.B} (ch : Changes p (p.col f) j.val) :
    f.val i = s*j.val f := by
  obtain ⟨g,same,ne⟩ : ∃ g : S.B, p.col g = p.col f ∧ j.val f ≠ j.val g := by
    obtain ⟨u,v,hu,hv,diff⟩ := ch
    by_cases e : j.val f = j.val u
    · exact ⟨v,hv,fun h => diff (e.symm.trans h)⟩
    · exact ⟨u,hu,e⟩
  have diff := o f g same.symm
  have ne' : f.val i ≠ g.val i := by
    rw [← sub_ne_zero,diff]
    exact mul_ne_zero (sign_ne_zero sg) (sub_ne_zero.mpr ne)
  have signs : ∀ u : S.B, IsSign (j.val u) := rows_signs S.signs _ (E.sub j.property)
  rw [sign_neg_of_ne (S.signs _ g.property i) (S.signs _ f.property i) ne'.symm,
    sign_neg_of_ne (signs g) (signs f) ne.symm] at diff
  linarith only [diff]

end SignProjection.Split
end
