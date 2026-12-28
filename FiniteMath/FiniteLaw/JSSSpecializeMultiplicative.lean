module

public import FiniteMath.FiniteLaw.JSSSpecialize

@[expose] public section

/-!
# A specialization reflecting multiplicative incidences

Including products of letters in the auxiliary alphabet ensures that
no new proportionality pattern can be created by reduction modulo q.
The same specialization works for all matrix dimensions.
-/

namespace JSS

theorem exists_specialization_multiplicative {ι F : Type*} [Finite ι]
    [Field F] [Algebra ℚ F] (a : ι → F) (bound : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), bound < q ∧ ∃ b : ι → ℤ_[q],
      (∀ i j, PadicInt.toZMod (b i) = PadicInt.toZMod (b j) ↔ a i = a j) ∧
      (∀ i, PadicInt.toZMod (b i) = 0 ↔ a i = 0) ∧
      (∀ i, b i = 0 ↔ a i = 0) ∧
      (∀ i j l m, PadicInt.toZMod (b i) * PadicInt.toZMod (b j) =
        PadicInt.toZMod (b l) * PadicInt.toZMod (b m) ↔ a i * a j = a l * a m) ∧
      ∀ m n (M : Matrix (Fin m) (Fin n) ι),
        (M.map (fun i ↦ (b i : ℚ_[q]))).rank ≤ (M.map a).rank := by
  let x (i : Option (ι ⊕ (ι × ι))) : F :=
    i.elim 0 (Sum.elim a (fun ij => a ij.1 * a ij.2))
  let y (ij : Option (ι ⊕ (ι × ι)) × Option (ι ⊕ (ι × ι))) := (x ij.1 - x ij.2)⁻¹
  let S := Set.range x ∪ Set.range y
  let R := Algebra.adjoin ℚ S
  have hS : S.Finite := (Set.finite_range x).union (Set.finite_range y)
  have : Algebra.FiniteType ℚ R :=
    R.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨S, hS, rfl⟩)
  let u : Option (ι ⊕ (ι × ι)) → R :=
    fun i ↦ ⟨x i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩
  let v : Option (ι ⊕ (ι × ι)) × Option (ι ⊕ (ι × ι)) → R :=
    fun ij ↦ ⟨y ij, Algebra.subset_adjoin (Or.inr ⟨ij, rfl⟩)⟩
  obtain ⟨q, hq, hbound, f, hf⟩ :=
    exists_bounded_specialization (Set.range u ∪ Set.range v)
      ((Set.finite_range u).union (Set.finite_range v)) bound
  let z : Option (ι ⊕ (ι × ι)) → ℤ_[q] := fun i ↦ ⟨f (u i), hf _ (Or.inl ⟨i, rfl⟩)⟩
  let w : Option (ι ⊕ (ι × ι)) × Option (ι ⊕ (ι × ι)) → ℤ_[q] :=
    fun ij ↦ ⟨f (v ij), hf _ (Or.inr ⟨ij, rfl⟩)⟩
  have heq (i j : Option (ι ⊕ (ι × ι))) :
      PadicInt.toZMod (z i) = PadicInt.toZMod (z j) ↔ x i = x j := by
    constructor
    · intro h
      by_contra hne
      have hinv : (u i - u j) * v (i,j) = 1 := by
        apply Subtype.ext
        exact mul_inv_cancel₀ (sub_ne_zero.mpr hne)
      have hprod : (z i - z j) * w (i,j) = 1 := by
        apply PadicInt.ext
        rw [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_one]
        change (f (u i) - f (u j)) * f (v (i,j)) = 1
        rw [← map_sub, ← map_mul, hinv, map_one]
      have hz := congrArg PadicInt.toZMod hprod
      rw [map_mul, map_sub, h, sub_self, zero_mul, map_one] at hz
      exact zero_ne_one hz
    · intro h
      have hu : u i = u j := Subtype.ext h
      exact congrArg PadicInt.toZMod (PadicInt.ext (congrArg f hu))
  have hz : z none = 0 := by
    have hu : u none = 0 := Subtype.ext rfl
    apply PadicInt.coe_eq_zero.mp
    exact (congrArg f hu).trans (map_zero f)
  let b (i : ι) := z (some (Sum.inl i))
  have hzero (i : ι) : PadicInt.toZMod (b i) = 0 ↔ a i = 0 := by
    have h := heq (some (Sum.inl i)) none
    rw [hz, map_zero] at h
    exact h
  have hmul (i j : ι) : z (some (Sum.inr (i,j))) = b i * b j := by
    have hu : u (some (Sum.inr (i,j))) = u (some (Sum.inl i)) * u (some (Sum.inl j)) :=
      Subtype.ext rfl
    apply PadicInt.ext
    change f (u (some (Sum.inr (i,j)))) = f (u (some (Sum.inl i))) * f (u (some (Sum.inl j)))
    rw [hu, map_mul]
  refine ⟨q, hq, hbound, b, fun i j ↦ heq (some (Sum.inl i)) (some (Sum.inl j)),
    hzero, ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      exact (hzero i).mp (by rw [h, map_zero])
    · intro h
      have hu : u (some (Sum.inl i)) = 0 := Subtype.ext h
      exact PadicInt.coe_eq_zero.mp ((congrArg f hu).trans (map_zero f))
  · intro i j l m
    simpa [hmul, x, map_mul] using heq (some (Sum.inr (i,j))) (some (Sum.inr (l,m)))
  · intro m n M
    exact rank_specialization_le (M.map (fun i ↦ u (some (Sum.inl i)))) f R.val.toRingHom
      Subtype.val_injective

end JSS
