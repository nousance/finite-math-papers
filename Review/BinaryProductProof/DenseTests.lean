module

public import Review.BinaryProductProof.PairCoordinates

@[expose] public section

/-!
# Dense column sets and removal of a single type

In a system with more than three quarters of the available oriented
rows, every column agrees up to sign with a member of a basis. Each
basis direction has a pair of rows differing on just that direction
and its negative.
-/

noncomputable section
namespace SignProjection
open Finset Module
open scoped Classical

lemma IsSign.times {x y : ℝ} (h : IsSign x) (g : IsSign y) : IsSign (x*y) := by
  rcases h with rfl|rfl
  · simpa using g
  · simpa using g.neg

namespace System
variable (S : System)

def basis := Classical.choice (complete (empty_subset S.B))

lemma basis_size : #S.basis.U = S.rank := by
  have e := S.basis.size
  have zero : dim (∅ : Finset (S.I → ℝ)) = 0 := by
    rw [dim, space, coe_empty, Submodule.span_empty, finrank_bot]
  rw [zero, add_zero] at e
  exact e

lemma rank_le_b : S.rank ≤ S.b := by
  have h := card_le_card (S.basis.within (empty_subset _) S.closed)
  rw [S.basis.many (show Closed (∅ : Finset (S.I → ℝ)) by simp [Closed]),
    S.basis_size, S.card_b, card_empty] at h
  omega

lemma rank_le_a : S.rank ≤ S.a := by simpa using S.swap.rank_le_b

lemma rank_pos : 0 < S.rank := by
  have h := S.b_bound
  have := S.b_pos
  apply Nat.pos_of_ne_zero
  intro e
  rw [e, pow_zero] at h
  omega

def codes := univ.image (rowEval S.basis.U)

lemma basis_expansion {f : S.I → ℝ} (hf : f ∈ S.B) :
    ∃ L : (S.basis.U → ℝ) →ₗ[ℝ] ℝ, ∀ i, f i = L (rowEval S.basis.U i) := by
  obtain ⟨L,g,hg,e⟩ := S.basis.represent hf
  have hz : g = 0 := by simpa [space] using hg
  exact ⟨L,fun i => by simpa [hz] using e i⟩

lemma code_inj : Function.Injective (rowEval S.basis.U) := by
  intro i j e
  apply S.sep
  intro f hf
  obtain ⟨L,r⟩ := S.basis_expansion hf
  rw [r i, r j, e]

lemma code_signed : S.codes ⊆ cube S.basis.U := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact mem_cube.mpr fun j => S.signs _ (S.basis.sub j.property) i

def Dense := 3 * 2^S.rank < 4 * Fintype.card S.I

lemma code_dense (h : S.Dense) : 3 * #(cube S.basis.U) < 4 * #S.codes := by
  unfold codes
  rw [card_cube, Fintype.card_coe, S.basis_size, card_image_of_injective _ S.code_inj,
    card_univ]
  exact h

lemma dense_cover (h : S.Dense) {f : S.I → ℝ} (hf : f ∈ S.B) :
    ∃ j : S.basis.U, f = j.val ∨ f = - j.val := by
  obtain ⟨L,e⟩ := S.basis_expansion hf
  have valid : ∀ v ∈ S.codes, IsSign (L v + 0) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rw [add_zero, ← e]
    exact S.signs _ hf i
  have nz : L ≠ 0 := by
    intro hz
    let i := Classical.arbitrary S.I
    exact sign_ne_zero (S.signs f hf i) (by rw [e, hz]; rfl)
  obtain ⟨_,j,σ,hs,r⟩ := rigid S.code_signed (S.code_dense h) L 0 valid nz
  have eq : f = σ • j.val := by
    funext i
    rw [e, r]
    rfl
  exact ⟨j,by rcases hs with rfl|rfl <;> simp [eq]⟩

lemma dense_size (h : S.Dense) : S.b = S.rank := by
  have sub : S.B ⊆ S.basis.U ∪ S.basis.U.image Neg.neg := by
    intro f hf
    obtain ⟨j,hj|hj⟩ := S.dense_cover h hf
    · exact mem_union_left _ (hj.symm ▸ j.property)
    · exact mem_union_right _ (mem_image.mpr ⟨_,j.property,hj.symm⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ neg_injective, S.card_b, S.basis_size] at bound
  have := S.rank_le_b
  omega

lemma dense_witness (h : S.Dense) {f : S.I → ℝ} (hf : f ∈ S.B) :
    ∃ i j : S.I, i ≠ j ∧ ∀ g ∈ S.B, g i ≠ g j → g = f ∨ g = -f := by
  obtain ⟨k,hk⟩ := S.dense_cover h hf
  have lower := twins_lower k S.code_signed
  have upper := S.code_dense h
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(twins k S.codes) by omega)
  obtain ⟨v₀,v₁⟩ := mem_twins.mp hv
  have sign := mem_cube.mp (S.code_signed v₀) k
  obtain ⟨i,_,e⟩ := mem_image.mp v₀
  obtain ⟨j,_,e'⟩ := mem_image.mp v₁
  refine ⟨i,j,?_,?_⟩
  · rintro rfl
    rw [e] at e'
    exact sign.ne_neg (by simpa [flip] using congrFun e' k)
  intro g hg diff
  obtain ⟨l,hl⟩ := S.dense_cover h hg
  have lk : l = k := by
    by_contra ne
    have same : l.val j = l.val i := by
      change rowEval _ j l = rowEval _ i l
      rw [e', e]
      simp [flip, ne]
    rcases hl with rfl | rfl <;> simp [same] at diff
  subst l
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;> simp

end System

namespace Cut.Frame
variable {D : Cut} (F : Frame D)
include F

lemma contrast_lower {v w : ↥(D.sᶜ : Finset D.S.I) → ℝ} (hv : v ∈ D.X)
    (hw : w ∈ D.X) (ne : v ≠ w) :
    #D.s ≤ #(disagreements v w) := by
  let f := pad D.sᶜ v + F.z
  let g := pad D.sᶜ w + F.z
  have diff : f ≠ g := by
    intro e
    have e' : pad D.sᶜ v = pad D.sᶜ w := add_right_cancel e
    have := congrArg (restrict D.sᶜ) e'
    rw [restrict_pad, restrict_pad] at this
    exact ne this
  apply (D.minimal.least _ (F.with_contrast hv) _ (F.with_contrast hw) diff).trans
  have sub : disagreements f g ⊆ (disagreements v w).image Subtype.val := by
    intro i hi
    have e := (mem_disagreements i f g).mp hi
    by_cases h : i ∈ D.sᶜ
    · refine mem_image.mpr ⟨⟨i,h⟩,(mem_disagreements _ v w).mpr ?_,rfl⟩
      exact fun eq => e (by simp [f,g,pad_at _ h,eq])
    · exact (e (by simp [f,g,pad_off _ h])).elim
  exact (card_le_card sub).trans card_image_le

lemma ratio (many : 2 ≤ D.x) : 2 * D.a₁ ≤ D.a₀ := by
  obtain ⟨v,hv⟩ := D.X_ne
  have small : #({v,-v} : Finset _) < #D.X := by
    have e := card_insert_le v ({-v} : Finset _)
    rw [card_singleton] at e
    rw [D.x_count]
    omega
  obtain ⟨w,hw,not⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,mem_singleton,not_or] at not
  have a := F.contrast_lower hw hv not.1
  have b := F.contrast_lower hw (D.X_closed v hv) not.2
  have eq : disagreements w (-v) = (disagreements w v)ᶜ := by
    ext i
    simp only [mem_disagreements, mem_compl, Pi.neg_apply, not_not]
    rcases D.X_signs w hw i with e|e <;> rcases D.X_signs v hv i with f|f <;>
      norm_num [e,f]
  have u := card_compl_add_card (disagreements w v)
  rw [Fintype.card_coe,D.a₀_count] at u
  rw [eq,D.a₁_count] at b
  rw [D.a₁_count] at a
  omega

end Cut.Frame
end SignProjection
