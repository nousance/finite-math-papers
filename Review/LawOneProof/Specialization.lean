module

public import Review.LawOneProof.Cover

/-! Retain the number field in the specialization. First specialize
and clear denominators. Then choose a prime and embedding preserving
all specified products modulo that prime. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace JSS.Proper.SquareProof

open Matrix Finset JSS.Moving
open scoped Classical

universe u

theorem integral_rescale {ι : Type} [Fintype ι] {F : Type u} [Field F] [Algebra ℚ F]
    (a : ι → F) {K : Type u} [Field K] [NumberField K] (z : ι → K)
    (hz0 : Function.Injective z) (hz : ∀ i, z i = 0 ↔ a i = 0)
    (hm : ∀ i j l m, z i * z j = z l * z m ↔ a i * a j = a l * a m)
    (hrank : ∀ m n (M : Matrix (Fin m) (Fin n) ι), (M.map z).rank ≤ (M.map a).rank) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (c : ι → K),
      Function.Injective c ∧ (∀ i, IsIntegral ℤ (c i)) ∧
      (∀ i, c i = 0 ↔ a i = 0) ∧
      (∀ i j l m, c i * c j = c l * c m ↔ a i * a j = a l * a m) ∧
      ∀ m n (M : Matrix (Fin m) (Fin n) ι), (M.map c).rank ≤ (M.map a).rank := by
  have : Algebra.IsAlgebraic ℤ K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).mpr inferInstance
  obtain ⟨d,hd,hT⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (univ.image z)
  have hd' : (d : K) ≠ 0 := by exact_mod_cast hd
  refine ⟨K,inferInstance,inferInstance,fun i => (d : K) * z i,?_,?_,?_,?_,?_⟩
  · intro i j hij
    exact hz0 (mul_left_cancel₀ hd' hij)
  · intro i
    simpa only [zsmul_eq_mul] using hT _ (mem_image_of_mem z (mem_univ i))
  · intro i
    simp [hd',hz]
  · intro i j l m
    rw [mul_mul_mul_comm (d : K) (z i),mul_mul_mul_comm (d : K) (z l),
      mul_right_inj' (mul_ne_zero hd' hd')]
    exact hm i j l m
  · intro m n M
    have hmul := Matrix.rank_mul_le_right ((d : K) • (1 : Matrix (Fin m) (Fin m) K)) (M.map z)
    rw [Matrix.smul_mul,Matrix.one_mul] at hmul
    exact hmul.trans (hrank m n M)

theorem integral_image {ι : Type} [Fintype ι] {F : Type u} [Field F] [Algebra ℚ F]
    (a : ι → F) (ha : Function.Injective a) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (c : ι → K),
      Function.Injective c ∧ (∀ i, IsIntegral ℤ (c i)) ∧
      (∀ i, c i = 0 ↔ a i = 0) ∧
      (∀ i j l m, c i * c j = c l * c m ↔ a i * a j = a l * a m) ∧
      ∀ m n (M : Matrix (Fin m) (Fin n) ι), (M.map c).rank ≤ (M.map a).rank := by
  let x (i : Option (ι ⊕ (ι × ι))) : F :=
    i.elim 0 (Sum.elim a (fun ij => a ij.1 * a ij.2))
  let y (ij : Option (ι ⊕ (ι × ι)) × Option (ι ⊕ (ι × ι))) := (x ij.1 - x ij.2)⁻¹
  let S := Set.range x ∪ Set.range y
  let R := Algebra.adjoin ℚ S
  have hS : S.Finite := (Set.finite_range x).union (Set.finite_range y)
  have : Algebra.FiniteType ℚ R :=
    R.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨S,hS,rfl⟩)
  let u : Option (ι ⊕ (ι × ι)) → R :=
    fun i ↦ ⟨x i, Algebra.subset_adjoin (Or.inl ⟨i,rfl⟩)⟩
  let v : Option (ι ⊕ (ι × ι)) × Option (ι ⊕ (ι × ι)) → R :=
    fun ij ↦ ⟨y ij, Algebra.subset_adjoin (Or.inr ⟨ij,rfl⟩)⟩
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let K := R ⧸ I
  let := Ideal.Quotient.field I
  have : FiniteDimensional ℚ K := finite_of_finite_type_of_isJacobsonRing ℚ K
  have : NumberField K := NumberField.of_module_finite ℚ K
  let π : R →+* K := Ideal.Quotient.mk I
  have heq (i j : Option (ι ⊕ (ι × ι))) : π (u i) = π (u j) ↔ x i = x j := by
    constructor
    · intro h
      by_contra hne
      have hinv : (u i - u j) * v (i,j) = 1 := Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
      have := congrArg π hinv
      rw [map_mul,map_sub,h,sub_self,zero_mul,map_one] at this
      exact zero_ne_one this
    · intro h
      exact congrArg π (Subtype.ext h)
  let z (i : ι) := π (u (some (.inl i)))
  have hz (i : ι) : z i = 0 ↔ a i = 0 := by
    have h := heq (some (.inl i)) none
    rw [show u none = 0 from Subtype.ext rfl,map_zero] at h
    exact h
  have hm (i j : ι) : π (u (some (.inr (i,j)))) = z i * z j :=
    (congrArg π (show u (some (.inr (i,j))) = u (some (.inl i)) * u (some (.inl j))
      from Subtype.ext rfl)).trans (map_mul π _ _)
  refine integral_rescale a z ?_ hz ?_ ?_
  · intro i j h
    exact ha ((heq (some (.inl i)) (some (.inl j))).mp h)
  · intro i j l m
    rw [← hm,← hm]
    exact heq _ _
  · intro m n M
    exact rank_specialization_le (M.map (fun i ↦ u (some (Sum.inl i)))) π R.val.toRingHom
      Subtype.val_injective

theorem padic_image {ι : Type} [Fintype ι] {K : Type*} [Field K] [NumberField K]
    (a : ι → K) (ha : Function.Injective a) :
    ∃ (q : ℕ) (_ : Fact q.Prime), Fintype.card ι < q ∧ ∃ (A : ι → ℤ_[q]) (φ : K →+* ℚ_[q]),
      (∀ i, φ (a i) = A i) ∧ Function.Injective (fun i => PadicInt.toZMod (A i)) ∧
      SameProducts a (fun i => PadicInt.toZMod (A i)) := by
  let x (i : Option (ι ⊕ (ι × ι))) : K :=
    i.elim 0 (Sum.elim a (fun ij => a ij.1 * a ij.2))
  let y (ij : Option (ι ⊕ (ι × ι)) × Option (ι ⊕ (ι × ι))) := (x ij.1 - x ij.2)⁻¹
  let T := (univ.image x) ∪ (univ.image y)
  obtain ⟨q,hq,hcard,φ,hφ⟩ := exists_number_field_padic T (Fintype.card ι)
  let z : Option (ι ⊕ (ι × ι)) → ℤ_[q] :=
    fun i ↦ ⟨φ (x i),hφ _ (mem_union_left _ (mem_image_of_mem x (mem_univ i)))⟩
  let v : Option (ι ⊕ (ι × ι)) × Option (ι ⊕ (ι × ι)) → ℤ_[q] :=
    fun ij ↦ ⟨φ (y ij),hφ _ (mem_union_right _ (mem_image_of_mem y (mem_univ ij)))⟩
  have heq (i j : Option (ι ⊕ (ι × ι))) :
      PadicInt.toZMod (z i) = PadicInt.toZMod (z j) ↔ x i = x j := by
    constructor
    · intro h
      by_contra hne
      have hinv : (x i - x j) * y (i,j) = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hne)
      have hprod : (z i - z j) * v (i,j) = 1 := by
        apply PadicInt.ext
        rw [PadicInt.coe_mul,PadicInt.coe_sub,PadicInt.coe_one]
        change (φ (x i) - φ (x j)) * φ (y (i,j)) = 1
        rw [← map_sub,← map_mul,hinv,map_one]
      have hz := congrArg PadicInt.toZMod hprod
      rw [map_mul,map_sub,h,sub_self,zero_mul,map_one] at hz
      exact zero_ne_one hz
    · intro h
      exact congrArg PadicInt.toZMod (PadicInt.ext (congrArg φ h))
  let A (i : ι) := z (some (.inl i))
  have hm (i j : ι) : z (some (.inr (i,j))) = A i * A j := by
    apply PadicInt.ext
    exact map_mul φ (a i) (a j)
  refine ⟨q,hq,hcard,A,φ.toRingHom,fun _ => rfl,
    fun i j h => ha ((heq (some (.inl i)) (some (.inl j))).mp h),?_,?_⟩
  · intro i
    have h := heq (some (.inl i)) none
    rw [show z none = 0 from PadicInt.coe_eq_zero.mp (map_zero φ),map_zero] at h
    exact h
  · intro i j l m
    simpa [hm,x,map_mul] using heq (some (.inr (i,j))) (some (.inr (l,m)))

end JSS.Proper.SquareProof
