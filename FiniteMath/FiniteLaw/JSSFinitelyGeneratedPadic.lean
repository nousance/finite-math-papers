module

public import FiniteMath.FiniteLaw.JSSPadicRoot
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

/-!
# Bounded p-adic points of finitely generated rational algebras

Taking any maximal ideal reduces the existence problem to a finite field extension of
the rationals. This step can lose algebraic information, but it respects every identity.
One common denominator keeps an entire prescribed finite set in the integer ring.
-/

namespace JSS

/-- An embedding of a finite extension sending a specified finite set into the
p-adic integers, at some prime larger than the supplied bound. -/
theorem exists_number_field_padic {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (T : Finset K) (bound : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), bound < q ∧
      ∃ f : K →ₐ[ℚ] ℚ_[q], ∀ x ∈ T, ‖f x‖ ≤ 1 := by
  have : Algebra.IsAlgebraic ℤ K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).mpr inferInstance
  obtain ⟨d, hd, hT⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ T
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  obtain ⟨q, hq, hbound, z, hz⟩ := exists_large_padic_root (minpoly ℚ pb.gen)
    (Algebra.IsSeparable.isSeparable ℚ pb.gen)
    (minpoly.natDegree_pos pb.isIntegral_gen).ne' (max bound d.natAbs)
  let f := pb.lift z hz
  refine ⟨q, hq, (max_lt_iff.mp hbound).1, f, ?_⟩
  intro x hx
  have hu : ‖(d : ℚ_[q])‖ = 1 := by
    rw [← PadicInt.norm_intCast_eq_padic_norm]
    apply (PadicInt.norm_le_one _).antisymm
    rw [← not_lt, PadicInt.norm_intCast_lt_one_iff, Int.ofNat_dvd_left]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hd) (max_lt_iff.mp hbound).2
  have hi : IsIntegral ℤ_[q] (f (d • x)) := ((hT x hx).map f).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hle : ‖f (d • x)‖ ≤ 1 := by
    rw [← hy, PadicInt.algebraMap_apply, ← PadicInt.norm_def]
    exact PadicInt.norm_le_one y
  rwa [zsmul_eq_mul, map_mul, map_intCast, norm_mul, hu, one_mul] at hle

/-- A nontrivial finite type rational algebra admits a p-adic specialization
which is integral on any specified finite subset. There is no injectivity claim. -/
theorem exists_bounded_specialization {R : Type*} [CommRing R] [Nontrivial R]
    [Algebra ℚ R] [Algebra.FiniteType ℚ R] (T : Set R) (hT : T.Finite) (bound : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), bound < q ∧
      ∃ f : R →+* ℚ_[q], ∀ x ∈ T, ‖f x‖ ≤ 1 := by
  classical
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field I
  have : FiniteDimensional ℚ (R ⧸ I) :=
    finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ I)
  let π := Ideal.Quotient.mk I
  obtain ⟨q, hq, hbound, f, hf⟩ :=
    exists_number_field_padic (hT.image π).toFinset bound
  refine ⟨q, hq, hbound, f.toRingHom.comp π, ?_⟩
  intro x hx
  exact hf (π x) ((hT.image π).mem_toFinset.mpr ⟨x, hx, rfl⟩)

end JSS
