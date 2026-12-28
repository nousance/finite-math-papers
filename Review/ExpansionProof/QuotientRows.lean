module

public import Review.ExpansionProof.Model
public import Review.ExpansionProof.QuotientLattice
public import Review.ExpansionProof.MeanDefs

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset
open scoped Classical

variable {m l : ℕ} {A : ZMatrix m l}

variable {q : ℕ} {v : Fin m → ℤ}

/-- Pairing with a fixed integral row followed by reduction modulo q. -/
def residuePairing (q : ℕ) (v : Fin m → ℤ) : (Fin m → ℤ) →+ ZMod q where
  toFun x := ((v ⬝ᵥ x : ℤ) : ZMod q)
  map_zero' := by simp
  map_add' x y := by simp [dotProduct_add]

/-- An annihilator of every column kills their entire integer span. -/
theorem kills.range_le_ker (hv : kills q v A) :
    LinearMap.range A.mulVecLin ≤ (residuePairing q v).toIntLinearMap.ker := by
  rintro _ ⟨u, rfl⟩
  change ((v ⬝ᵥ (A *ᵥ u) : ℤ) : ZMod q) = 0
  rw [Matrix.dotProduct_mulVec, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (hv j) _)

/-- A row satisfying all modular column tests descends to the quotient. -/
def quotientRowHom (hv : kills q v A) : ColumnQuotient A →+ ZMod q :=
  ((LinearMap.range A.mulVecLin).liftQ (residuePairing q v).toIntLinearMap
    hv.range_le_ker).toAddMonoidHom

theorem quotientRowHom_apply (hv : kills q v A) (x : Fin m → ℤ) :
    quotientRowHom hv (columnClass A x) = ((v ⬝ᵥ x : ℤ) : ZMod q) := rfl

theorem quotientRowHom_surjective_iff (hv : kills q v A) :
    Function.Surjective (quotientRowHom hv) ↔ primitive q v := by
  have htest (x : Fin m → ℤ) :
      quotientRowHom hv (columnClass A x) = 1 ↔ (q : ℤ) ∣ (∑ i, v i * x i) - 1 := by
    rw [quotientRowHom_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, Int.cast_one, sub_eq_zero]
    rfl
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h 1
    obtain ⟨x, rfl⟩ := columnClass_surjective A a
    exact ⟨x, (htest x).mp ha⟩
  · rintro ⟨x, hx⟩ a
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨n • columnClass A x, ?_⟩
    rw [map_zsmul, (htest x).mpr hx, zsmul_eq_mul, mul_one]

variable [NeZero q]

/-- Choose canonical representatives for the images of the basis columns. -/
def rowOfHom (A : ZMatrix m l) (f : ColumnQuotient A →+ ZMod q) : Fin m → Fin q :=
  fun i => ⟨(f (columnClass A (Pi.single i 1))).val, ZMod.val_lt _⟩

theorem rowOfHom_basis (f : ColumnQuotient A →+ ZMod q) (i : Fin m) :
    (liftRow (rowOfHom A f) i : ZMod q) = f (columnClass A (Pi.single i 1)) := by
  simp [liftRow, rowOfHom]

/-- The images on the basis compute the homomorphism on every class. -/
theorem rowOfHom_eval (f : ColumnQuotient A →+ ZMod q) (x : Fin m → ℤ) :
    f (columnClass A x) = ((liftRow (rowOfHom A f) ⬝ᵥ x : ℤ) : ZMod q) := by
  conv_lhs => rw [integer_basis_expansion x]
  rw [map_sum, map_sum, dotProduct, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, Int.cast_mul, rowOfHom_basis, mul_comm]

theorem rowOfHom_kills (f : ColumnQuotient A →+ ZMod q) :
    kills q (liftRow (rowOfHom A f)) A := by
  intro j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change ((liftRow (rowOfHom A f) ⬝ᵥ A.col j : ℤ) : ZMod q) = 0
  rw [← rowOfHom_eval, columnClass_col, map_zero]

theorem rowOfHom_quotientRowHom {w : Fin m → Fin q} (hw : kills q (liftRow w) A) :
    rowOfHom A (quotientRowHom hw) = w := by
  funext i
  apply Fin.ext
  change (quotientRowHom hw (columnClass A (Pi.single i 1))).val = (w i).val
  rw [quotientRowHom_apply, dotProduct_single_one, liftRow, Int.cast_natCast,
    ZMod.val_natCast_of_lt (w i).isLt]

/-- Residue annihilators are exactly homomorphisms from the column quotient to ZMod q. -/
def residueRowEquiv (A : ZMatrix m l) (q : ℕ) [NeZero q] :
    {w : Fin m → Fin q // kills q (liftRow w) A} ≃ (ColumnQuotient A →+ ZMod q) where
  toFun w := quotientRowHom w.property
  invFun f := ⟨rowOfHom A f, rowOfHom_kills f⟩
  left_inv w := Subtype.ext (rowOfHom_quotientRowHom w.property)
  right_inv f := by
    apply DFunLike.ext
    intro a
    obtain ⟨x, rfl⟩ := columnClass_surjective A a
    exact (rowOfHom_eval f x).symm

end FiniteMath.Boundary
end
