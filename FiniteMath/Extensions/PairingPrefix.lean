module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

/-!
The second removal dominates the first on each prefix of layers.

The perfect pairing is written as a map to the complex characters.
For a quotient map q and the remaining subgroup R, its inverse image
must be the annihilator of y. It is enough to assume one direction
of this property. No classification of pairings is used.
-/
namespace PairingPrefix

open QuotientAddGroup

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

abbrev torsionAt (A : Type*) [AddCommGroup A] (n : ℕ) :=
  (nsmulAddMonoidHom (α := A) n).ker

abbrev multiples (A : Type*) [AddCommGroup A] (n : ℕ) :=
  (nsmulAddMonoidHom (α := A) n).range

private def nested (n : ℕ) (R : AddSubgroup H) :
    (torsionAt R n) ≃ (R.comap (torsionAt H n).subtype) where
  toFun z := ⟨⟨z.val.val, by
    change n • z.val.val = 0
    have h : n • z.val = 0 := z.property
    exact congrArg (fun x : R => x.val) h⟩, z.val.property⟩
  invFun w := ⟨⟨w.val.val,w.property⟩, by
    change n • (⟨w.val.val,w.property⟩ : R) = 0
    exact Subtype.ext (show n • w.val.val = 0 from w.val.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A perfect pairing represents every character on G/nG by an
element of G killed by n. -/
theorem detects (b : G ≃+ AddChar G ℂ) (n : ℕ)
    (χ : AddChar (G ⧸ multiples G n) ℂ) :
    ∃ x : G, n • x = 0 ∧ ∀ z, b x z = χ (mk' (multiples G n) z) := by
  let π := mk' (multiples G n)
  obtain ⟨x,hx⟩ := b.surjective (χ.compAddMonoidHom π)
  refine ⟨x, ?_, fun z => by rw [hx]; rfl⟩
  apply b.injective
  rw [map_nsmul, hx, map_zero]
  apply AddChar.ext
  intro z
  have hz : π (n • z) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨z,rfl⟩
  rw [AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow, AddChar.compAddMonoidHom_apply, hz]
  exact AddChar.map_zero_eq_one _

variable [Finite G] [Finite H]

/-- Multiplicative (C2). For n = p^t the log base p of the order on
the left counts the first drops up to t. The log ratio of the two
torsion sizes counts the second drops up to t. -/
theorem second_removal (b : G ≃+ AddChar G ℂ) (y : G) (q : G →+ H)
    (R : AddSubgroup H) (ann : ∀ z, q z ∈ R → b z y = 1) (n : ℕ) :
    addOrderOf (mk' (multiples G n) y) * Nat.card (torsionAt R n) ≤
      Nat.card (torsionAt H n) := by
  let S := torsionAt H n
  let K := R.comap S.subtype
  let D := Nat.card (S ⧸ K)
  have order : addOrderOf (mk' (multiples G n) y) ≤ D := by
    refine addOrderOf_le_of_nsmul_eq_zero Nat.card_pos ?_
    apply AddChar.forall_apply_eq_zero.mp
    intro χ
    obtain ⟨z,hz,hχ⟩ := detects b n χ
    have hq : q z ∈ S := by
      change n • q z = 0
      rw [← map_nsmul, hz, map_zero]
    let w : S := ⟨q z, hq⟩
    have hD : D • mk' K w = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
    rw [← map_nsmul] at hD
    have h : q (D • z) ∈ R := by
      rw [map_nsmul]
      exact (show D • w ∈ K from (QuotientAddGroup.eq_zero_iff _).mp hD)
    rw [← map_nsmul, ← hχ, AddChar.map_nsmul_eq_pow]
    simpa only [map_nsmul, AddChar.nsmul_apply] using ann _ h
  have eq : Nat.card (torsionAt R n) = Nat.card K := Nat.card_congr (nested n R)
  rw [eq]
  exact (Nat.mul_le_mul_right _ order).trans_eq
    K.card_eq_card_quotient_mul_card_addSubgroup.symm

end PairingPrefix
