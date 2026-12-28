module

public import Review.BinaryProductProof.SplitTrace

@[expose] public section

/-!
# Orientations of the terminal columns

Assign one direction to each pair of opposite tests. A lift of either
orientation can be moved to the other fibre by multiplying by the
relative sign. Thus variation on actual rows depends only on direction,
and constant row values agree after normalization.
-/

noncomputable section
namespace SignProjection.Split

open Finset Length
open scoped Classical

/-- Label all projective directions and record the sign of each test. -/
theorem directions (T : System) :
    ∃ (g : T.B → Fin T.b) (t : T.B → ℝ), Function.Surjective g ∧
      (∀ c, IsSign (t c)) ∧ ∀ c d, g c = g d → ∀ i, t c*c.val i = t d*d.val i := by
  obtain ⟨R,sub,len,opp⟩ := T.orient
  let e : Fin T.b ≃ R := (Finset.equivFinOfCardEq len).symm
  let signed (x : Fin T.b × Bool) : T.B :=
    if x.2 then ⟨-(e x.1).val, T.closed _ (sub (e x.1).property)⟩
    else ⟨(e x.1).val, sub (e x.1).property⟩
  have bij : Function.Bijective signed := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [T.card_b,Nat.mul_comm]⟩
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have same := congrArg (fun x : T.B => x.val) h
    cases b <;> cases c <;> simp [signed] at same
    · exact Prod.ext same rfl
    · exact (opp _ (e j).property (same ▸ (e i).property)).elim
    · exact (opp _ (e i).property (same.symm ▸ (e j).property)).elim
    · exact Prod.ext same rfl
  let a := Equiv.ofBijective signed bij
  have entry (c : T.B) (i : T.I) :
      Model.bit (a.symm c).2 * c.val i = (e (a.symm c).1).val i := by
    obtain ⟨⟨j,b⟩,rfl⟩ := a.surjective c
    rw [a.symm_apply_apply]
    change Model.bit b * (signed (j,b)).val i = (e j).val i
    cases b <;> simp [signed,Model.bit]
  refine ⟨fun c => (a.symm c).1, fun c => Model.bit (a.symm c).2, ?_,
    fun _ => Model.bit_sign _, ?_⟩
  · exact fun j => ⟨a (j,false), congrArg Prod.fst (a.symm_apply_apply (j,false))⟩
  · intro c d same i
    change (a.symm c).1 = (a.symm d).1 at same
    rw [entry,entry,same]

variable {S T : System}

/-- A row constant on the fibre of c reads the same normalized value
on every lift of an equivalent direction d. -/
lemma normalized (p : Trace S T) {c d : T.B} {s t : ℝ} (hs : IsSign s) (ht : IsSign t)
    (same : ∀ i, s*c.val i = t*d.val i) {f f' : S.B} (h : p.col f = c)
    (h' : p.col f' = d) {i : S.I} (flat : ¬ Changes p c (rowEval S.B i)) :
    s*f.val i = t*f'.val i := by
  have mem : (s*t) • f'.val ∈ S.B := by
    rcases hs.times ht with e | e
    · rw [e,one_smul]
      exact f'.property
    · rw [e,neg_one_smul]
      exact S.closed _ f'.property
  let g : S.B := ⟨_,mem⟩
  have val (x : S.I) : s*g.val x = t*f'.val x := by
    change s * (s*t*f'.val x) = _
    rw [← mul_assoc, ← mul_assoc, show s*s = 1 by rcases hs with rfl|rfl <;> simp, one_mul]
  have lift : p.col g = c := by
    apply Subtype.ext
    funext x
    apply mul_left_cancel₀ (sign_ne_zero hs)
    rw [p.table, val, ← p.table, h', same x]
  have eq : f.val i = g.val i := by
    by_contra ne
    exact flat ⟨f,g,h,lift,ne⟩
  rw [eq, val]

private lemma changes_of_same (p : Trace S T) {c d : T.B} {s t : ℝ}
    (hs : IsSign s) (ht : IsSign t) (same : ∀ i, s*c.val i = t*d.val i) (i : S.I)
    (ch : Changes p c (rowEval S.B i)) : Changes p d (rowEval S.B i) := by
  by_contra flat
  obtain ⟨g,hg⟩ := p.onto d
  obtain ⟨f,f',h,h',ne⟩ := ch
  have eq {a : S.B} (ha : p.col a = c) : t*g.val i = s*a.val i :=
    normalized p ht hs (fun x => (same x).symm) hg ha flat
  exact ne (mul_left_cancel₀ (sign_ne_zero hs) ((eq h).symm.trans (eq h')))

/-- Whether an actual row varies on a fibre is independent of orientation. -/
lemma changes_iff (p : Trace S T) {c d : T.B} {s t : ℝ} (hs : IsSign s) (ht : IsSign t)
    (same : ∀ i, s*c.val i = t*d.val i) {v : S.B → ℝ} (hv : v ∈ SignProjection.rows S.B) :
    Changes p c v ↔ Changes p d v := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact ⟨changes_of_same p hs ht same i, changes_of_same p ht hs (fun x => (same x).symm) i⟩

end SignProjection.Split
end
