module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Kernel counts for a block of an arbitrary finite abelian group.

The application of the last theorem to vector groups modulo p^t is
the prefix inequality in the path argument. The two adjoint identities
encode symmetry in the original block and transposition on the border.
-/

namespace BorderKernel

open QuotientAddGroup

variable {A D : Type*} [AddCommGroup A] [AddCommGroup D]

private theorem accounting (f : A →+ D) :
    Nat.card A = Nat.card f.range * Nat.card f.ker := by
  rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (quotientKerEquivRange f).toEquiv]

def out (C : A →+ A) (V : D →+ A) := (mk' C.range).comp V

def back (C : A →+ A) (T : A →+ D) := T.comp C.ker.subtype

variable [Finite A] [Finite D]

/-- The number of distinct border images in the old cokernel is at
most the number of images of the old kernel under the return map. -/
theorem comparison (b : A ≃+ AddChar A ℂ) (e : D ≃+ AddChar D ℂ)
    (C : A →+ A) (V : D →+ A) (T : A →+ D)
    (sym : ∀ z x, b (C z) x = b z (C x))
    (adj : ∀ z y, e y (T z) = b z (V y)) :
    Nat.card (out C V).range ≤ Nat.card (back C T).range := by
  classical
  let S := (back C T).range
  let R : D →+ AddChar S ℂ := {
    toFun := fun y => (e y).compAddMonoidHom S.subtype
    map_zero' := by rw [map_zero]; rfl
    map_add' := fun x y => by rw [map_add]; rfl
  }
  have h : R.ker ≤ (out C V).ker := by
    intro y hy
    change R y = 0 at hy
    change out C V y = 0
    apply AddChar.forall_apply_eq_zero.mp
    intro χ
    obtain ⟨z,hz⟩ := b.surjective (χ.compAddMonoidHom (mk' C.range))
    have c : C z = 0 := by
      apply b.injective
      apply AddChar.ext
      intro x
      have hx : mk' C.range (C x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩
      rw [sym, hz, AddChar.compAddMonoidHom_apply, hx, map_zero b]
      exact AddChar.map_zero_eq_one _
    have v : e y (T z) = 1 := by
      let w : S := ⟨T z, ⟨⟨z,c⟩,rfl⟩⟩
      exact (show (R y) w = 1 by rw [hy]; rfl)
    rw [adj, hz] at v
    exact v
  have kern : Nat.card R.ker ≤ Nat.card (out C V).ker :=
    Nat.card_le_card_of_injective (fun x => (⟨x.val,h x.property⟩ : (out C V).ker))
      (by intro x y he; exact Subtype.ext (congrArg (fun z : (out C V).ker => z.val) he))
  have first : Nat.card (out C V).range ≤ Nat.card R.range := by
    apply (Nat.mul_le_mul_right_iff (Nat.card_pos (α := R.ker))).mp
    calc
      _ ≤ Nat.card (out C V).range * Nat.card (out C V).ker :=
        Nat.mul_le_mul_left _ kern
      _ = _ := (accounting (out C V)).symm.trans (accounting R)
  let _ := Fintype.ofFinite S
  have t : Nat.card (AddChar S ℂ) = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
  exact first.trans ((Nat.card_le_card_of_injective
    (fun x : R.range => x.val) Subtype.val_injective).trans_eq t)

/-- Multiplicative prefix bound. If the old kernel and new coordinates
have sizes k and b, and the border image in the old cokernel has size
v, the enlarged kernel has size at most kb/v². -/
theorem kernel_bound (b : A ≃+ AddChar A ℂ) (e : D ≃+ AddChar D ℂ)
    (C : A →+ A) (V : D →+ A) (T : A →+ D) (B : A × D →+ A × D)
    (sym : ∀ z x, b (C z) x = b z (C x))
    (adj : ∀ z y, e y (T z) = b z (V y))
    (block : ∀ x y, (B (x,y)).1 = C x + V y)
    (border : ∀ x, (B (x,0)).2 = T x) :
    Nat.card B.ker * Nat.card (out C V).range ^ 2 ≤ Nat.card C.ker * Nat.card D := by
  let π : B.ker →+ D := (AddMonoidHom.snd A D).comp B.ker.subtype
  have sub : π.range ≤ (out C V).ker := by
    rintro _ ⟨⟨⟨x,y⟩,he⟩,rfl⟩
    change B (x,y) = 0 at he
    have a := block x y
    rw [he, Prod.fst_zero] at a
    change mk' C.range (V y) = 0
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨-x, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right a.symm⟩
  have r : Nat.card π.range ≤ Nat.card (out C V).ker :=
    Nat.card_le_card_of_injective (fun x => (⟨x.val,sub x.property⟩ : (out C V).ker))
      (by intro x y he; exact Subtype.ext (congrArg (fun z : (out C V).ker => z.val) he))
  have hv (z : π.ker) : z.val.val.2 = 0 := z.property
  have hc (z : π.ker) : C z.val.val.1 = 0 := by
    have a := block z.val.val.1 z.val.val.2
    rw [Prod.mk.eta, show B z.val.val = 0 from z.val.property,
      hv z, map_zero, add_zero] at a
    exact a.symm
  have ht (z : π.ker) : T z.val.val.1 = 0 := by
    rw [← border, ← hv z, Prod.mk.eta, show B z.val.val = 0 from z.val.property]
    exact (hv z).symm
  let f : π.ker → (back C T).ker := fun z => ⟨⟨z.val.val.1,hc z⟩,ht z⟩
  have fi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg (fun a : (back C T).ker => a.val.val) h) ((hv x).trans (hv y).symm)
  have l := Nat.card_le_card_of_injective f fi
  have c := comparison b e C V T sym adj
  calc
    _ = (Nat.card (out C V).range * Nat.card π.ker) *
        (Nat.card (out C V).range * Nat.card π.range) := by rw [accounting π]; ring
    _ ≤ (Nat.card (back C T).range * Nat.card (back C T).ker) *
        (Nat.card (out C V).range * Nat.card (out C V).ker) :=
      Nat.mul_le_mul (Nat.mul_le_mul c l) (Nat.mul_le_mul_left _ r)
    _ = _ := by rw [← accounting (back C T), ← accounting (out C V)]

end BorderKernel
