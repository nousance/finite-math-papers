module

public import FiniteMath.FiniteLaw.JSSFinitelyGeneratedPadic
public import FiniteMath.FiniteLaw.JSSSpecializationRank

@[expose] public section

/-!
# One specialization for every matrix over a finite alphabet

Place the alphabet and all inverse differences in a finitely generated rational
algebra. Adjoining zero as a temporary letter also keeps nonzero letters nonzero.
The specialization may lose rank but cannot increase it. In particular every
original corank event is contained in its p-adic counterpart on the same indices.
-/

namespace JSS

/-- A finite alphabet in any field over the rationals can be specialized at
arbitrarily large primes. Even if zero is absent, no letter is sent to zero by
accident. The prime and specialization are fixed before the dimensions are chosen. -/
theorem exists_specialization_with_zero {ι F : Type*} [Finite ι] [Field F] [Algebra ℚ F]
    (a : ι → F) (bound : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), bound < q ∧ ∃ b : ι → ℤ_[q],
      (∀ i j, PadicInt.toZMod (b i) = PadicInt.toZMod (b j) ↔ a i = a j) ∧
      (∀ i, PadicInt.toZMod (b i) = 0 ↔ a i = 0) ∧
      (∀ i, b i = 0 ↔ a i = 0) ∧
      ∀ m n (M : Matrix (Fin m) (Fin n) ι),
        (M.map (fun i ↦ (b i : ℚ_[q]))).rank ≤ (M.map a).rank := by
  let x (i : Option ι) := i.elim (0 : F) a
  let y (ij : Option ι × Option ι) := (x ij.1 - x ij.2)⁻¹
  let S := Set.range x ∪ Set.range y
  let R := Algebra.adjoin ℚ S
  have hS : S.Finite := (Set.finite_range x).union (Set.finite_range y)
  have : Algebra.FiniteType ℚ R :=
    R.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨S, hS, rfl⟩)
  let u : Option ι → R := fun i ↦ ⟨x i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)⟩
  let v : Option ι × Option ι → R := fun ij ↦ ⟨y ij, Algebra.subset_adjoin (Or.inr ⟨ij, rfl⟩)⟩
  obtain ⟨q, hq, hbound, f, hf⟩ :=
    exists_bounded_specialization (Set.range u ∪ Set.range v)
      ((Set.finite_range u).union (Set.finite_range v)) bound
  let z : Option ι → ℤ_[q] := fun i ↦ ⟨f (u i), hf _ (Or.inl ⟨i, rfl⟩)⟩
  let w : Option ι × Option ι → ℤ_[q] := fun ij ↦ ⟨f (v ij), hf _ (Or.inr ⟨ij, rfl⟩)⟩
  have heq (i j : Option ι) : PadicInt.toZMod (z i) = PadicInt.toZMod (z j) ↔ x i = x j := by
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
  let b (i : ι) := z (some i)
  have hzero (i : ι) : PadicInt.toZMod (b i) = 0 ↔ a i = 0 := by
    have h := heq (some i) none
    rw [hz, map_zero] at h
    exact h
  refine ⟨q, hq, hbound, b, fun i j ↦ heq (some i) (some j), hzero, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      exact (hzero i).mp (by rw [h, map_zero])
    · intro h
      have hu : u (some i) = 0 := Subtype.ext h
      exact PadicInt.coe_eq_zero.mp ((congrArg f hu).trans (map_zero f))
  · intro m n M
    exact rank_specialization_le (M.map (fun i ↦ u (some i))) f R.val.toRingHom
      Subtype.val_injective

/-- The residue and rank statement specialized to a finite real alphabet. -/
theorem exists_specialization {ι : Type*} [Finite ι] (a : ι → ℝ) (bound : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), bound < q ∧ ∃ b : ι → ℤ_[q],
      (∀ i j, PadicInt.toZMod (b i) = PadicInt.toZMod (b j) ↔ a i = a j) ∧
      (∀ i, PadicInt.toZMod (b i) = 0 ↔ a i = 0) ∧
      ∀ m n (M : Matrix (Fin m) (Fin n) ι),
        (M.map (fun i ↦ (b i : ℚ_[q]))).rank ≤ (M.map a).rank := by
  obtain ⟨q, hq, hbound, b, heq, hz, _, hr⟩ := exists_specialization_with_zero a bound
  exact ⟨q, hq, hbound, b, heq, hz, hr⟩

/-- For an alphabet with distinct letters the residue map is injective. -/
theorem exists_specialization_injective {ι : Type*} [Finite ι] (a : ι → ℝ)
    (ha : Function.Injective a) (bound : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), bound < q ∧ ∃ b : ι → ℤ_[q],
      Function.Injective (fun i ↦ PadicInt.toZMod (b i)) ∧
      (∀ i, PadicInt.toZMod (b i) = 0 ↔ a i = 0) ∧
      ∀ m n (M : Matrix (Fin m) (Fin n) ι),
        (M.map (fun i ↦ (b i : ℚ_[q]))).rank ≤ (M.map a).rank := by
  obtain ⟨q, hq, hbound, b, heq, hz, hr⟩ := exists_specialization a bound
  exact ⟨q, hq, hbound, b, fun {i j} h ↦ ha ((heq i j).mp h), hz, hr⟩

/-- Transfer the actual weighted corank event without changing the sample space
or the masses. One specialization works simultaneously for all n and k. -/
theorem exists_specialization_mass {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : Function.Injective a) (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (bound : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime), bound < q ∧ ∃ b : ι → ℤ_[q],
      Function.Injective (fun i ↦ PadicInt.toZMod (b i)) ∧
      (∀ i, PadicInt.toZMod (b i) = 0 ↔ a i = 0) ∧
      ∀ n k : ℕ,
        (∑ M : Matrix (Fin n) (Fin n) ι,
          if (M.map a).rank + k ≤ n then ∏ i, ∏ j, w (M i j) else 0) ≤
        (∑ M : Matrix (Fin n) (Fin n) ι,
          if (M.map (fun i ↦ (b i : ℚ_[q]))).rank + k ≤ n then ∏ i, ∏ j, w (M i j) else 0) := by
  obtain ⟨q, hq, hbound, b, heq, hz, hr⟩ := exists_specialization_injective a ha bound
  refine ⟨q, hq, hbound, b, heq, hz, ?_⟩
  intro n k
  apply Finset.sum_le_sum
  intro M _
  split
  next h => rw [ite_eq_left ((Nat.add_le_add_right (hr n n M) k).trans h)]
  next =>
    split
    · exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (hpos _).le
    · exact le_rfl

end JSS
