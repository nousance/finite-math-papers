module

public import Review.BinaryProductProof.SpectrumWord

@[expose] public section

/-!
# Reading column coordinates on ordinary rows

Both orientations of the ordinary words together occupy more than half
of the sign cube. An edge in each direction then separates any two
coordinates, even up to sign. Restoring the distinguished exceptional
row separates the two slots on a common coordinate.
-/

noncomputable section
namespace SignProjection.Spectrum.Code

open Finset Hierarchy Labels
open scoped Classical

variable {I J : Type} [Fintype I] {h : ℕ} {E : Finset I} {z : I}

private def oriented (d : Code E J h) (p : Bool × Outside E) (a : Fin h) : ℝ :=
  turn p.1 (turn ((d.word p.2).val a) 1)

private lemma oriented_sign (d : Code E J h) (p : Bool × Outside E) (a : Fin h) :
    IsSign (oriented d p a) :=
  turn_sign _ (Model.bit_sign _)

private lemma oriented_injective (d : Code E J h) (hs : 1 ≤ h) :
    Function.Injective (oriented d) := by
  intro p q he
  have e : (p.1,d.word p.2) = (q.1,d.word q.2) :=
    (word_normalize hs (oriented d q) (oriented_sign d q)).unique
      (fun a => congrFun he a) (fun _ => rfl)
  have eb := congrArg Prod.fst e
  have ew := congrArg Prod.snd e
  exact Prod.ext eb (d.word.injective ew)

private def phase (d : Code E J h) (j : J) := d.cs j ^^ (d.slot j).2

private lemma ordinary_value (d : Code E J h) (z : I) (i : Outside E) (j : J) :
    d.decode z i.val j = turn (d.rs i.val)
      (turn (phase d j) (turn ((d.word i).val (d.slot j).1) 1)) := by
  rw [d.outside, turn_order (d.cs j) (d.rs i.val), turn_product (d.cs j)]
  rfl

variable [Fintype J]

private lemma coordinate_unique (d : Code E J h) (r : RangeOK E J h)
    {a b : Fin h} {p q : Bool}
    (he : ∀ i, turn p (turn ((d.word i).val a) 1) = turn q (turn ((d.word i).val b) 1)) :
    a = b ∧ p = q := by
  let S := univ.image (oriented d)
  have sub : S ⊆ cube (Fin h) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_cube.mpr (oriented_sign d i)
  have hs : 1 ≤ h := le_trans (by decide : 1 ≤ 5) r.size
  have dense : #(cube (Fin h)) < 2 * #S := by
    have hj : Fintype.card J ≤ 2*h := by have := r.columns; omega
    have large := (abundant r.size hj r.high).1
    have small := r.small
    rw [card_cube, Fintype.card_fin, pow_step hs,
      card_image_of_injective _ (oriented_injective d hs), card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_coe, card_compl]
    unfold H at large
    omega
  have agree (v) (hv : v ∈ S) : turn p (v a) = turn q (v b) := by
    obtain ⟨⟨t,i⟩,_,rfl⟩ := mem_image.mp hv
    unfold oriented
    rw [turn_order p t, turn_order q t, he i]
  have lower := twins_lower a sub
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(SignProjection.twins a S) by omega)
  obtain ⟨v₁,v₂⟩ := mem_twins.mp hv
  have sign := mem_cube.mp (sub v₁) a
  have e := agree v v₁
  have same : b = a := by
    by_contra ne
    have f := agree _ v₂
    simp only [flip, ite_true, ite_eq_right ne] at f
    have eq := congrArg (turn p) (e.trans f.symm)
    rw [turn_twice, turn_twice] at eq
    exact sign.ne_neg eq
  subst b
  refine ⟨rfl, ?_⟩
  cases p <;> cases q <;> first | rfl | exact (sign.ne_neg e).elim | exact (sign.ne_neg e.symm).elim

private lemma ordinary_agreement (d : Code E J h) (z : I) (r : RangeOK E J h)
    {j k : J} {t : Bool}
    (he : ∀ i : Outside E, d.decode z i.val j = turn t (d.decode z i.val k)) :
    (d.slot j).1 = (d.slot k).1 ∧ phase d j = (t ^^ phase d k) := by
  apply coordinate_unique d r
  intro i
  have e := he i
  rw [ordinary_value, ordinary_value, turn_order t (d.rs i.val)] at e
  have f := congrArg (turn (d.rs i.val)) e
  rw [turn_twice, turn_twice, turn_product t] at f
  exact f

/-- Projected column classes are exactly the fibres of the coordinate map. -/
theorem reflects (d : Code E J h) (z : I) (r : RangeOK E J h) :
    ReflectsClasses (d.decode z) E d.slot := by
  intro j k
  unfold group
  rw [same_class]
  constructor
  · rintro ⟨t,he⟩
    exact (ordinary_agreement d z r (j := j) (k := k) (t := t) he).1
  · intro hc
    refine ⟨phase d j ^^ phase d k, fun i => ?_⟩
    change d.decode z i.val j = turn (phase d j ^^ phase d k) (d.decode z i.val k)
    rw [ordinary_value, ordinary_value, hc, turn_order _ (d.rs i.val),
      ← turn_product (phase d j) (phase d k), turn_twice]

private lemma full_agreement (d : Code E J h) (hz : z ∈ E) (r : RangeOK E J h)
    (j k : J) (t : Bool) (he : ∀ i, d.decode z i j = turn t (d.decode z i k)) :
    j = k ∧ t = false := by
  obtain ⟨coord,tag⟩ := ordinary_agreement d z r (j := j) (k := k) (t := t) (fun i => he i.val)
  have col : d.cs j = (t ^^ d.cs k) := by
    have e := he z
    rw [d.inside z hz, d.inside z hz, turn_order (d.cs j) (d.rs z),
      turn_order (d.cs k) (d.rs z), turn_order t (d.rs z)] at e
    have f := congrArg (turn (d.rs z)) e
    rw [turn_twice, turn_twice, turn_product t] at f
    simp only [rel, true_or, ite_true] at f
    exact Witness.turn_inj f
  have side : (d.slot j).2 = (d.slot k).2 := by
    unfold phase at tag
    rw [col, Bool.xor_assoc, Bool.xor_right_inj, Bool.xor_right_inj] at tag
    exact tag
  have same := d.slot.injective (Prod.ext coord side)
  subst k
  refine ⟨rfl, ?_⟩
  cases t
  · rfl
  · cases hh : d.cs j <;> simp [hh] at col

/-- The anchor separates the orientations, so no full columns coincide up to sign. -/
theorem columns (d : Code E J h) (hz : z ∈ E) (r : RangeOK E J h) :
    Reduced (d.decode z).col := by
  constructor
  · exact fun j k he => (full_agreement d hz r j k false he).1
  · exact fun j k he => (by decide : true ≠ false) (full_agreement d hz r j k true he).2

end SignProjection.Spectrum.Code
end
