module

public import Review.BinaryProductProof.SplitSpace

@[expose] public section

/-! # A dense fibre on the remaining coordinates

The column trace and the selected row evaluations distinguish all
columns. Averaging their counts gives a fibre occupying more than
three quarters of a k-dimensional cube. Its size forces all k remaining
coordinates to be present, and each coordinate varies in this fibre.
-/

noncomputable section
namespace SignProjection.Split

open Finset Length
open scoped Classical

variable {S T : System} {h k : ℕ} {p : Trace S T}

lemma fibre_in (E : Basis p) (c : T.B) : fibre E c ⊆ cube E.U := by
  intro v hv
  obtain ⟨f,_,rfl⟩ := mem_image.mp hv
  exact mem_cube.mpr fun j => rows_signs S.signs _ (E.sub j.property) f

private lemma total (E : Basis p) :
    ∑ c : T.B, #(fibre E c) = 2*S.b := by
  have size (c : T.B) : #(fibre E c) = #(p.group c) := by
    apply card_image_iff.mpr
    intro f hf g hg e
    exact p.inject E ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm) e
  simp only [size, Trace.group]
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ _ => mem_univ _),
    card_univ, Fintype.card_coe, S.card_b]

/-- The selected coordinates account for the entire rank difference.
One column of the terminal system has a rich fibre of lifts. -/
theorem thick (a : Above S h) (p : Trace S T) (d : Dense S T h k) (E : Basis p) :
    #E.U = k ∧ ∃ c : T.B, Rich E c := by
  have upper : #E.U ≤ k := by
    have n := E.size
    rw [dim_rows] at n
    change #E.U + SignProjection.dim p.X = S.rank at n
    have := p.dim d
    have := a.rank
    have := d.size
    omega
  obtain ⟨c,hc⟩ : ∃ c : T.B, 3*2^k < 4*#(fibre E c) := by
    by_contra! small
    have bound := sum_le_sum (s := univ) (fun c _ => small c)
    rw [← mul_sum, total E, sum_const, card_univ, Fintype.card_coe, T.card_b,
      d.width, smul_eq_mul] at bound
    linarith only [bound, d.cols, Nat.zero_le (2^k)]
  have size : #E.U = k := by
    apply le_antisymm upper
    by_contra! short
    have cap := card_le_card (fibre_in E c)
    rw [card_cube, Fintype.card_coe] at cap
    have power := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.succ_le_of_lt short)
    rw [pow_succ] at power
    omega
  exact ⟨size,c,by rwa [Rich,card_cube,Fintype.card_coe,size]⟩

lemma varies (E : Basis p) {c : T.B} (r : Rich E c) (j : E.U) : Changes p c j.val := by
  have count := twins_lower j (fibre_in E c)
  unfold Rich at r
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(twins j (fibre E c)) by omega)
  obtain ⟨h₁,h₂⟩ := mem_twins.mp hv
  have sign := mem_cube.mp (fibre_in E c h₁) j
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h₁
  obtain ⟨g,hg,eq⟩ := mem_image.mp h₂
  refine ⟨f,g,(mem_filter.mp hf).2,(mem_filter.mp hg).2,?_⟩
  change rowEval E.U f j ≠ rowEval E.U g j
  rw [eq, show flip j (rowEval E.U f) j = -rowEval E.U f j by simp [flip]]
  exact sign.ne_neg

end SignProjection.Split
