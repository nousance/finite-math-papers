module

public import Review.BinaryProductProof.SpectrumCode

@[expose] public section

/-!
# Reading the label from a slot assignment

The first component of a slot is constant precisely on each projected
column class. Read it on the chosen representative. This gives an
injection into the coordinates, hence a bijection by the projection
count. The remaining bits are read directly from the code.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Labels
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {h : ℕ} {E : Finset I}
    {A : Matrix I J ℝ}

/-- Once the slots reflect the projected column classes, the class
labelling and both kinds of orientation bits are forced. -/
theorem label_unique (p : High A h) (small : E.card ≤ 2) (m : Minimal A E)
    (u : Code E J h) (z : I) (refl : ReflectsClasses A E u.slot) :
    ∃! L : Label A E h, Aligned A z u L := by
  let f : Classes A E → Fin h := fun c => (u.slot c.out).1
  have rep (c : Classes A E) : group A E c.out = c := representative _ c
  have coord (j : J) : (u.slot j).1 = f (group A E j) :=
    (refl _ _).mp (rep _).symm
  have inj : Function.Injective f := fun c d eq =>
    (rep c).symm.trans (((refl _ _).mpr eq).trans (rep d))
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin]
    exact ⟨inj,(p.projection small m.1).2⟩
  refine ⟨(Equiv.ofBijective f bij,fun c => (u.slot c.out).2,u.rs z),
    ⟨rfl,coord,fun _ => rfl⟩,?_⟩
  intro L aligned
  refine Prod.ext (Equiv.ext ?_) (Prod.ext (funext ?_) aligned.1.symm)
  · intro c
    have hc := aligned.2.1 c.out
    rw [rep c] at hc
    exact hc.symm
  · exact fun c => (aligned.2.2 c).symm

end SignProjection.Spectrum
