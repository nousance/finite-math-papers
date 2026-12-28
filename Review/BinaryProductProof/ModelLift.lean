module

public import Review.BinaryProductProof.Model

@[expose] public section

/-!
# Lifting a direct equality model through one isolated point

With one disagreement pair the two extra rows are the chosen row and
its opposite. A test is recorded by its restriction and its sign on the
chosen row. Minimality makes this record injective. When there are no
single restrictions, the two sets of records have the same size.
-/

noncomputable section
namespace SignProjection.Model

open Finset
open scoped Classical

variable (D : Cut)

/-- Both orientations of the new point. -/
private def extra (b : Bool) : D.S.I := if b then D.S.opposite D.i else D.i

private lemma extra_mem (b : Bool) : extra D b ∈ D.s := by
  cases b
  · exact D.hi
  · exact (D.minimal.stable (D.S.opposite_apply D.i)).mpr D.hi

private lemma extra_value (b : Bool) (f : D.S.B) :
    f.val (extra D b) = bit b * f.val D.i := by
  cases b
  · exact (one_mul _).symm
  · rw [show extra D true = D.S.opposite D.i from rfl,
      D.S.opposite_apply D.i _ f.property, show bit true = -1 from rfl, neg_one_mul]

private def attach : D.agree.I ⊕ Bool → D.S.I := Sum.elim Subtype.val (extra D)

private lemma attach_bijective (one : D.a₁ = 1) : Function.Bijective (attach D) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · have disjoint (i : D.agree.I) (b : Bool) : i.val ≠ extra D b := by
      intro he
      exact (mem_compl.mp i.property) (he.symm ▸ extra_mem D b)
    rintro (i|b) (j|c) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (disjoint i c he).elim
    · exact (disjoint j b he.symm).elim
    · obtain ⟨f,hf⟩ := D.S.has
      have h : bit b * f D.i = bit c * f D.i :=
        (extra_value D b ⟨f,hf⟩).symm.trans ((congrArg f he).trans (extra_value D c ⟨f,hf⟩))
      exact congrArg Sum.inr (bit_inj (mul_right_cancel₀ (sign_ne_zero (D.S.signs _ hf D.i)) h))
  · rw [Fintype.card_sum, Fintype.card_bool, D.agree.card_a, D.S.card_a, D.a_eq, one]
    change 2*D.a₀ + 2 = 2*(D.a₀ + 1)
    omega

/-- A projected test and the independent sign on the extra point. -/
private def record (f : D.S.B) : D.agree.B × Bool :=
  (⟨restrict D.sᶜ f.val, mem_image_of_mem _ f.property⟩,
    Classical.choose (bit_surj (D.S.signs _ f.property D.i)))

private lemma record_sign (f : D.S.B) : bit (record D f).2 = f.val D.i :=
  Classical.choose_spec (bit_surj (D.S.signs _ f.property D.i))

private lemma record_bijective (none : D.y = 0) : Function.Bijective (record D) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro f g h
    apply Subtype.ext
    by_contra ne
    have same : restrict D.sᶜ f.val = restrict D.sᶜ g.val :=
      congrArg (fun p => p.1.val) h
    have flip := D.minimal.flip D.S.signs f.property g.property ne same D.i D.hi
    have eq : f.val D.i = g.val D.i := by rw [← record_sign D f, h, record_sign]
    exact sign_ne_zero (D.S.signs _ f.property D.i) (by linarith only [eq, flip])
  · rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe,
      D.S.card_b, D.agree.card_b]
    change 2*D.S.b = 2*D.c*2
    rw [D.b_eq, D.c_eq, none]
    omega

/-- Use index zero for the added isolated point and shift the old ones. -/
private def splitPoint (s k : ℕ) : Point s (k+1) ≃ Point s k ⊕ Bool where
  toFun := Sum.elim (fun v => .inl (.inl v))
    (fun e => Fin.cases (.inr e.2) (fun j => .inl (.inr (j,e.2))) e.1)
  invFun := Sum.elim (Sum.elim Sum.inl (fun e => .inr (e.1.succ,e.2)))
    (fun b => .inr (0,b))
  left_inv := by
    rintro (v|⟨i,b⟩)
    · rfl
    · cases i using Fin.cases <;> rfl
  right_inv := by rintro ((v|⟨i,b⟩)|b) <;> rfl

private def splitTest (s k : ℕ) : Test s (k+1) ≃ Test s k × Bool where
  toFun j := ((j.1, Fin.tail j.2), j.2 0)
  invFun p := (p.1.1, Fin.cons p.2 p.1.2)
  left_inv j := by simp only [Fin.cons_self_tail]
  right_inv p := by simp only [Fin.tail_cons, Fin.cons_zero]

/-- Each prior test lifts with both signs on the one new isolated point. -/
theorem lift_direct {D : Cut} {s k : ℕ} (one : D.a₁ = 1) (none : D.y = 0)
    (prior : Direct D.agree s k) : Direct D.S s (k+1) := by
  obtain ⟨u,v,h⟩ := prior
  let rows := Equiv.ofBijective (attach D) (attach_bijective D one)
  let tests := Equiv.ofBijective (record D) (record_bijective D none)
  let u' := (splitPoint s k).trans ((Equiv.sumCongr u (Equiv.refl Bool)).trans rows)
  let v' := (splitTest s k).trans ((Equiv.prodCongr v (Equiv.refl Bool)).trans tests.symm)
  refine ⟨u', v', ?_⟩
  intro i j
  let f := v' j
  have info : record D f = (v (j.1, Fin.tail j.2), j.2 0) :=
    tests.apply_symm_apply (v (j.1, Fin.tail j.2), j.2 0)
  have old (z : Point s k) : f.val (u z).val = entry z (j.1, Fin.tail j.2) := by
    change value D.agree (u z) (record D f).1 = _
    rw [info]
    exact h _ _
  rcases i with w | ⟨r,b⟩
  · exact old (.inl w)
  · cases r using Fin.cases with
    | zero =>
      change f.val (extra D b) = bit b * bit (j.2 0)
      rw [extra_value, ← record_sign D f, info]
    | succ r => exact old (.inr (r,b))

end SignProjection.Model
end
