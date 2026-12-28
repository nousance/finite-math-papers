module

public import Review.BinaryProductProof.LongRange

@[expose] public section

/-! # Cancelling a lifted difference on the changed rows

The difference of two lifts is zero or twice either sign on each
changed row. Of three adjustments by the contrast, at least one vanishes
there. On the agreement rows the three adjustments coincide and their
restriction is nonzero. Averaging gives a nonzero vector of small support.
-/

noncomputable section
namespace SignProjection.Length

open Finset Hierarchy Spectrum
open scoped Classical

private lemma triple_support {I : Type} [Fintype I] (s t : Finset I) (x y z : I → ℝ)
    (on : ∀ i ∈ s, x i = 0 ∨ y i = 0 ∨ z i = 0)
    (off : ∀ i ∉ s, i ∉ t → x i = 0 ∧ y i = 0 ∧ z i = 0) :
    #(disagreements x 0) + #(disagreements y 0) + #(disagreements z 0) ≤ 2*#s + 3*#t := by
  have each (i : I) :
      (if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0) +
          (if z i ≠ 0 then 1 else 0) ≤
        2*(if i ∈ s then 1 else 0) + 3*(if i ∈ t then 1 else 0) := by
    by_cases hi : i ∈ s
    · rcases on i hi with h|h|h <;> simp only [hi,h,ne_eq,not_true_eq_false,ite_true,
        ite_false] <;> split_ifs <;> omega
    by_cases ht : i ∈ t
    · simp only [ht,ite_true]
      split_ifs <;> omega
    simp [(off i hi ht).1,(off i hi ht).2.1,(off i hi ht).2.2]
  have total := sum_le_sum (s := univ) (fun i _ => each i)
  simpa only [sum_add_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter,
    disagreements, Pi.zero_apply, Nat.cast_id] using total

/-- Two projected columns agreeing off E yield a short nonzero vector in
the original column span, without a saturation assumption. -/
theorem cancel (D : Cut) {u : ℕ} (E : Finset D.agree.I) (size : E.card ≤ 2*u)
    (f : D.agree.I → ℝ) (hf : f ∈ D.agree.B) (g : D.agree.I → ℝ) (hg : g ∈ D.agree.B)
    (ne : g ≠ f) (off : restrict Eᶜ g = restrict Eᶜ f) :
    ∃ v ∈ space D.S.B, v ≠ 0 ∧
      3*(disagreements v 0).card ≤ 6*u + 4*D.a₁ := by
  obtain ⟨F,hF,rf⟩ := mem_image.mp hf
  obtain ⟨G,hG,rg⟩ := mem_image.mp hg
  obtain ⟨z,hz,rz,sgn⟩ := D.contrast_exists
  let w := G-F
  let a := z+z
  have hw : w ∈ space D.S.B :=
    (space D.S.B).sub_mem (Submodule.subset_span hG) (Submodule.subset_span hF)
  have ha : a ∈ space D.S.B := (space D.S.B).add_mem hz hz
  have res : restrict D.sᶜ w = g-f := by
    unfold w
    rw [map_sub,rg,rf]
    rfl
  have ra : restrict D.sᶜ a = 0 := by
    unfold a
    rw [map_add,rz,zero_add]
  have nz (v : D.S.I → ℝ) (e : restrict D.sᶜ v = g-f) : v ≠ 0 := by
    intro zero
    rw [zero, map_zero] at e
    exact ne (sub_eq_zero.mp e.symm)
  let T := E.image (fun j : D.agree.I => j.val)
  have on (i) (hi : i ∈ D.s) : w i = 0 ∨ (w-a) i = 0 ∨ (w+a) i = 0 := by
    rcases D.S.signs _ hF i with h|h <;> rcases D.S.signs _ hG i with k|k <;>
      rcases sgn i hi with l|l <;> norm_num [w,a,h,k,l]
  have away (i) (hi : i ∉ D.s) (ht : i ∉ T) :
      w i = 0 ∧ (w-a) i = 0 ∧ (w+a) i = 0 := by
    let j : D.agree.I := ⟨i,mem_compl.mpr hi⟩
    have hj : j ∉ E := fun h => ht (mem_image_of_mem _ h)
    have same : g j = f j := congrFun off ⟨j,mem_compl.mpr hj⟩
    have hiw : w i = g j - f j := congrFun res j
    have hia : a i = 0 := congrFun ra j
    simp [hiw,hia,same]
  have total := triple_support D.s T w (w-a) (w+a) on away
  have cap : #T ≤ 2*u := card_image_le.trans size
  rw [D.a₁_count] at total
  have best : 3*#(disagreements w 0) ≤ 6*u + 4*D.a₁ ∨
      3*#(disagreements (w-a) 0) ≤ 6*u + 4*D.a₁ ∨
      3*#(disagreements (w+a) 0) ≤ 6*u + 4*D.a₁ := by omega
  rcases best with h|h|h
  · exact ⟨w,hw,nz _ res,h⟩
  · exact ⟨w-a,(space D.S.B).sub_mem hw ha,nz _ (by rw [map_sub,ra,sub_zero,res]),h⟩
  · exact ⟨w+a,(space D.S.B).add_mem hw ha,nz _ (by rw [map_add,ra,add_zero,res]),h⟩

end SignProjection.Length
