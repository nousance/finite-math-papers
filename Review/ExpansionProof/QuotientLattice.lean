module

public import Review.ExpansionProof.Model
public import Review.ExpansionProof.QuotientClearing
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Exponent

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Matrix Finset
open scoped Classical

variable {m l : ℕ} {A : ZMatrix m l}

/-- The additive quotient by the integer span of the columns of A. -/
abbrev ColumnQuotient (A : ZMatrix m l) :=
  (Fin m → ℤ) ⧸ LinearMap.range A.mulVecLin

/-- Send an integer column to its class in the quotient. -/
def columnClass (A : ZMatrix m l) : (Fin m → ℤ) →ₗ[ℤ] ColumnQuotient A :=
  (LinearMap.range A.mulVecLin).mkQ

theorem columnClass_surjective (A : ZMatrix m l) : Function.Surjective (columnClass A) :=
  Submodule.mkQ_surjective _

theorem columnClass_zero_iff (A : ZMatrix m l) (x : Fin m → ℤ) :
    columnClass A x = 0 ↔ ∃ u : Fin l → ℤ, A *ᵥ u = x := by
  rw [columnClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  rfl

theorem columnClass_col (A : ZMatrix m l) (j : Fin l) :
    columnClass A (A.col j) = 0 :=
  (columnClass_zero_iff A _).mpr ⟨Pi.single j 1, A.mulVec_single_one j⟩

theorem integer_basis_expansion (x : Fin m → ℤ) :
    x = ∑ i, x i • (Pi.single i 1 : Fin m → ℤ) := by
  simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using
    ((Pi.basisFun ℤ (Fin m)).sum_repr x).symm

theorem columnClass_single (A : ZMatrix m l) (i : Fin m) (h : ℕ) :
    columnClass A (Pi.single i (h : ℤ)) = h • columnClass A (Pi.single i 1) := by
  rw [← map_nsmul, ← Pi.single_smul]
  simp

/-- Clearing every basis column is equivalent to killing the entire quotient. -/
theorem clears_iff_quotient_exponent_dvd (A : ZMatrix m l) (h : ℕ) :
    clears A h ↔ AddMonoid.exponent (ColumnQuotient A) ∣ h := by
  rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
  unfold clears
  simp_rw [← columnClass_zero_iff, columnClass_single]
  constructor
  · intro hbasis a
    obtain ⟨x, rfl⟩ := columnClass_surjective A a
    rw [integer_basis_expansion x, map_sum, Finset.smul_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_zsmul, smul_comm, hbasis, smul_zero]
  · exact fun ha i => ha _

/-- Full rational row rank gives a finite additive quotient. -/
theorem full.finite_columnQuotient (hA : full A) : Finite (ColumnQuotient A) := by
  obtain ⟨h, hpos, hc⟩ := hA.exists_clears
  have hd := (clears_iff_quotient_exponent_dvd A h).mp hc
  have ht := AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp hd
  have : IsAddFG (ColumnQuotient A) := Module.Finite.iff_addGroup_fg.mp inferInstance
  apply AddCommGroup.finite_of_fg_isAddTorsion
  exact fun a => isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨h, hpos, ht a⟩

/-- The common lower bound for clearing integers applies to the group exponent. -/
theorem largeExponent.le_quotient_exponent {κ : ℝ} (hA : largeExponent κ A) :
    Real.exp (κ * m) ≤ (AddMonoid.exponent (ColumnQuotient A) : ℝ) := by
  have : Finite (ColumnQuotient A) := hA.1.finite_columnQuotient
  apply hA.2 _ (Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite)
  exact (clears_iff_quotient_exponent_dvd A _).mpr (dvd_refl _)

end FiniteMath.Boundary
end
