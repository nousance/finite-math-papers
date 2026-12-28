module

public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Deterministic triangular representation of a modular row

The finite set of free positions indexes the columns. The integer matrix uses
only coefficients at strictly earlier columns of nonfree rows. No modular
vector or modulus is used to construct this matrix.
-/

@[expose] public section

namespace FiniteMath.Review.ExpansionIndex.Triangular

open Matrix

universe uι uκ

variable {m : ℕ}

/-- A position preceding row i, with no choices outside the strict prefix. -/
def earlier (i : Fin m) (j : Fin i.val) : Fin m :=
  ⟨j.val, lt_trans j.isLt i.isLt⟩

/-- Each free row is a coordinate vector. All other rows are obtained by recursion. -/
def entry (F : Finset (Fin m)) (a : Matrix (Fin m) (Fin m) ℤ)
    (k : ↥F) (i : Fin m) : ℤ :=
  if i ∈ F then
    if i = k.val then 1 else 0
  else
    ∑ j : Fin i.val, a i (earlier i j) * entry F a k (earlier i j)
termination_by i.val
decreasing_by exact j.isLt

/-- The integer array associated with the free set and the auxiliary choices. -/
def Z (F : Finset (Fin m)) (a : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (↥F) ℤ :=
  Matrix.of fun i k => entry F a k i

variable (F : Finset (Fin m)) (a : Matrix (Fin m) (Fin m) ℤ)

/-- The free rows in their natural order form an identity matrix. -/
theorem free_rows : (Z F a).submatrix (fun k : ↥F => k.val) id = 1 := by
  ext i j
  change entry F a j i.val = _
  rw [entry, ite_eq_left i.property, Matrix.one_apply]
  simp only [Subtype.val_inj]

/-- The defining recurrence in row coordinates. -/
theorem nonfree_row (i : Fin m) (hi : i ∉ F) (k : ↥F) :
    Z F a i k = ∑ j : Fin i.val, a i (earlier i j) * Z F a (earlier i j) k := by
  change entry F a k i = _
  rw [entry, ite_eq_right hi]
  rfl

/-- Later auxiliary choices and choices on free rows have no effect. -/
theorem entry_eq_of_agree (a' : Matrix (Fin m) (Fin m) ℤ)
    (hag : ∀ i, i ∉ F → ∀ j, j < i → a i j = a' i j)
    (i : Fin m) (k : ↥F) :
    Z F a i k = Z F a' i k := by
  by_cases hi : i ∈ F
  · change entry F a k i = entry F a' k i
    rw [entry, ite_eq_left hi]
    symm
    rw [entry, ite_eq_left hi]
  rw [nonfree_row F a i hi, nonfree_row F a' i hi]
  apply Finset.sum_congr rfl
  intro j _
  rw [hag i hi (earlier i j) j.isLt, entry_eq_of_agree a' hag (earlier i j) k]
termination_by i.val
decreasing_by exact j.isLt

/-- The sum of the individual row bounds. -/
theorem sum_pow_two (n : ℕ) :
    (∑ j : Fin n, (2 : ℤ) ^ j.val) = (2 : ℤ) ^ n - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℤ) ^ j)]
  simpa only [show (2 : ℤ) - 1 = 1 from rfl, mul_one] using geom_sum_mul (2 : ℤ) n

/-- A row-specific bound, including when there are no predecessors. -/
theorem abs_entry_le_pow_index
    (ha : ∀ i, i ∉ F → ∀ j, j < i → |a i j| ≤ 1)
    (i : Fin m) (k : ↥F) :
    |Z F a i k| ≤ (2 : ℤ) ^ i.val := by
  by_cases hi : i ∈ F
  · change |entry F a k i| ≤ _
    rw [entry, ite_eq_left hi]
    have h : (1 : ℤ) ≤ 2 ^ i.val := one_le_pow₀ (by decide)
    split
    · simpa only [abs_one] using h
    · simpa only [abs_zero] using le_trans (zero_le_one : (0 : ℤ) ≤ 1) h
  rw [nonfree_row F a i hi]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ j : Fin i.val, (2 : ℤ) ^ j.val := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_right (ha i hi (earlier i j) j.isLt)
        (abs_nonneg (Z F a (earlier i j) k))
      rw [one_mul] at h
      exact h.trans (abs_entry_le_pow_index ha (earlier i j) k)
    _ = (2 : ℤ) ^ i.val - 1 := sum_pow_two i.val
    _ ≤ _ := sub_le_self _ zero_le_one
termination_by i.val
decreasing_by exact j.isLt

/-- The uniform bound used in the determinant estimate. -/
theorem abs_entry_le_pow
    (ha : ∀ i, i ∉ F → ∀ j, j < i → |a i j| ≤ 1)
    (i : Fin m) (k : ↥F) :
    |Z F a i k| ≤ (2 : ℤ) ^ m :=
  (abs_entry_le_pow_index F a ha i k).trans (pow_le_pow_right₀ (by decide) i.isLt.le)

/-- On a free row the only nonzero entry has the column's own index. -/
theorem free_entry (i k : ↥F) :
    Z F a i.val k = if i = k then 1 else 0 := by
  change (Z F a).submatrix (fun k : ↥F => k.val) id i k = _
  rw [free_rows, Matrix.one_apply]

/-- The triangular equations use no coefficients beyond the strict prefix. -/
def Recurs {R : Type*} [CommRing R] (v : Fin m → R) : Prop :=
  ∀ i : Fin m, i ∉ F →
    v i = ∑ j : Fin i.val, (a i (earlier i j) : R) * v (earlier i j)

/-- Base change of the same integer array for every commutative ring. -/
def over (R : Type*) [CommRing R] : Matrix (Fin m) (↥F) R :=
  (Z F a).map (Int.castRingHom R)

variable {R : Type*} [CommRing R]

/-- The free coordinates recover the input for every choice of free values. -/
theorem recover_free (g : ↥F → R) (i : ↥F) :
    (over F a R *ᵥ g) i.val = g i := by
  have h : over F a R i.val = Pi.single i (1 : R) := by
    funext k
    simp [over, free_entry, Pi.single_apply, eq_comm]
  change over F a R i.val ⬝ᵥ g = _
  rw [h, single_dotProduct, one_mul]

/-- Applying the integer array always produces a solution to the triangular equations. -/
theorem recurs_mulVec (g : ↥F → R) : Recurs F a (over F a R *ᵥ g) := by
  intro i hi
  have h : over F a R i =
      ∑ j : Fin i.val, (a i (earlier i j) : R) • over F a R (earlier i j) := by
    funext k
    simp only [over, Matrix.map_apply, Int.coe_castRingHom, nonfree_row F a i hi,
      Int.cast_sum, Int.cast_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change over F a R i ⬝ᵥ g =
    ∑ j : Fin i.val, (a i (earlier i j) : R) * (over F a R (earlier i j) ⬝ᵥ g)
  rw [h, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul]

/-- Two solutions agreeing on the free coordinates agree at each position. -/
theorem eq_at_of_recurs {v w : Fin m → R} (hv : Recurs F a v) (hw : Recurs F a w)
    (hag : ∀ k : ↥F, v k.val = w k.val) (i : Fin m) : v i = w i := by
  by_cases hi : i ∈ F
  · exact hag ⟨i, hi⟩
  rw [hv i hi, hw i hi]
  apply Finset.sum_congr rfl
  intro j _
  rw [eq_at_of_recurs hv hw hag (earlier i j)]
termination_by i.val
decreasing_by exact j.isLt

/-- The representation is equivalent to the simultaneous triangular equations.
The free values are the original entries, with no dependence on a choice of basis. -/
theorem recurs_iff_representation (v : Fin m → R) :
    Recurs F a v ↔ v = (fun k : ↥F => v k.val) ᵥ* (over F a R)ᵀ := by
  rw [vecMul_transpose]
  constructor
  · intro hv
    exact funext (eq_at_of_recurs F a hv (recurs_mulVec F a _) fun k =>
      (recover_free F a (fun j : ↥F => v j.val) k).symm)
  · intro heq
    exact heq.symm ▸ recurs_mulVec F a (fun k : ↥F => v k.val)

/-- The modular representation in the order used by the paper.
The integer array was constructed independently of the modulus and of v. -/
theorem represent_mod (q : ℕ) (v : Fin m → ZMod q)
    (hv : ∀ i : Fin m, i ∉ F →
      v i = ∑ j : Fin i.val, (a i (earlier i j) : ZMod q) * v (earlier i j)) :
    v = (fun k : ↥F => v k.val) ᵥ* ((Z F a).map (Int.castRingHom (ZMod q)))ᵀ :=
  (recurs_iff_representation F a v).mp hv

/-- An explicit combination of the free entries represents every combination
of the full row. -/
theorem dotProduct_free (v : Fin m → R) (hv : Recurs F a v) (w : Fin m → R) :
    (fun k : ↥F => v k.val) ⬝ᵥ ((over F a R)ᵀ *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← (recurs_iff_representation F a v).mp hv]

/-- The free vector is primitive whenever the full row is primitive, including
at composite moduli with no individual unit entry. -/
theorem primitive_free (v : Fin m → R) (hv : Recurs F a v)
    (hprim : ∃ w : Fin m → R, v ⬝ᵥ w = 1) :
    ∃ z : ↥F → R, (fun k : ↥F => v k.val) ⬝ᵥ z = 1 := by
  obtain ⟨w, hw⟩ := hprim
  exact ⟨(over F a R)ᵀ *ᵥ w, (dotProduct_free F a v hv w).trans hw⟩

/-- In a solution the first nonzero coordinate must be free. -/
theorem first_nonzero_mem (v : Fin m → R) (hv : Recurs F a v)
    (i : Fin m) (hi : v i ≠ 0) (hz : ∀ j, j < i → v j = 0) : i ∈ F := by
  by_contra h
  apply hi
  rw [hv i h]
  apply Finset.sum_eq_zero
  intro j _
  rw [hz (earlier i j) j.isLt, mul_zero]

/-- Over a nontrivial ring a primitive solution has at least one free coordinate. -/
theorem free_nonempty [Nontrivial R] (v : Fin m → R) (hv : Recurs F a v)
    (hprim : ∃ w : Fin m → R, v ⬝ᵥ w = 1) : F.Nonempty := by
  obtain ⟨z, hz⟩ := primitive_free F a v hv hprim
  by_contra h
  let _ : IsEmpty (↥F) := ⟨fun k => h ⟨k.val, k.property⟩⟩
  simp [dotProduct] at hz

/-- The integer array projects any matrix with ternary entries to a matrix
with entries at most the sum of the geometric row bounds in absolute value. -/
theorem abs_projected_entry_le {κ : Type*} (A : Matrix (Fin m) κ ℤ)
    (ha : ∀ i, i ∉ F → ∀ j, j < i → |a i j| ≤ 1)
    (hA : ∀ i j, |A i j| ≤ 1) (k : ↥F) (j : κ) :
    |((Z F a)ᵀ * A) k j| ≤ (2 : ℤ) ^ m - 1 := by
  rw [Matrix.mul_apply, ← sum_pow_two m]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.transpose_apply, abs_mul]
  have h := mul_le_mul_of_nonneg_left (hA i j) (abs_nonneg (Z F a i k))
  rw [mul_one] at h
  exact h.trans (abs_entry_le_pow_index F a ha i k)

/-- Projection commutes with base change from the integers. -/
theorem cast_projected {κ : Type*} (R : Type*) [CommRing R] (A : Matrix (Fin m) κ ℤ) :
    ((Z F a)ᵀ * A).map (Int.castRingHom R) =
      (over F a R)ᵀ * A.map (Int.castRingHom R) := by
  ext i j
  exact (Int.castRingHom R).map_matrix_mul (Z F a)ᵀ A i j

/-- Applying the original row to the data is equivalent to applying its free
entries to the projected data. This also transfers a zero product. -/
theorem vecMul_projected {κ : Type*} (A : Matrix (Fin m) κ ℤ)
    (v : Fin m → R) (hv : Recurs F a v) :
    v ᵥ* A.map (Int.castRingHom R) =
      (fun k : ↥F => v k.val) ᵥ* ((Z F a)ᵀ * A).map (Int.castRingHom R) := by
  rw [cast_projected, ← vecMul_vecMul, ← (recurs_iff_representation F a v).mp hv]

/-- The projected data still have independent rows whenever the original data do.
Row independence is expressed as injectivity of left multiplication by a row. -/
theorem projected_injective {κ : Type*} (R : Type*) [CommRing R]
    (A : Matrix (Fin m) κ ℤ)
    (hA : Function.Injective fun v : Fin m → R => v ᵥ* A.map (Int.castRingHom R)) :
    Function.Injective fun g : ↥F → R =>
      g ᵥ* ((Z F a)ᵀ * A).map (Int.castRingHom R) := by
  rw [cast_projected]
  intro g h hgh
  have hz : over F a R *ᵥ g = over F a R *ᵥ h := by
    apply hA
    simpa only [vecMul_mulVec] using hgh
  funext i
  exact (recover_free F a g i).symm.trans ((congrFun hz i.val).trans (recover_free F a h i))

/-- The subtype-free spelling of the prefix sum in the final interface. -/
theorem sum_earlier {S : Type*} [AddCommMonoid S] (i : Fin m) (f : Fin m → S) :
    (∑ j : Fin i.val, f (earlier i j)) = ∑ j ∈ Finset.Iio i, f j := by
  refine Finset.sum_bij (fun j _ => earlier i j) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_Iio.mpr j.isLt
  · intro j _ k _ h
    exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
  · intro k hk
    have h : k < i := Finset.mem_Iio.mp hk
    exact ⟨⟨k.val, h⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    rfl

/-- The row conditions uniquely determine the integer array. -/
theorem eq_Z_of_rows (W : Matrix (Fin m) (↥F) ℤ)
    (hF : W.submatrix (fun i : ↥F => i.val) id = 1)
    (hW : ∀ i, i ∉ F → ∀ k, W i k = ∑ j ∈ Finset.Iio i, a i j * W j k) :
    W = Z F a := by
  ext i k
  have hv : Recurs F a (fun j => W j k) := by
    intro j hj
    simpa only [Int.cast_id] using
      (hW j hj k).trans (sum_earlier j (fun l => a j l * W l k)).symm
  have hw : Recurs F a (fun j => Z F a j k) := by
    intro j hj
    simpa only [Int.cast_id] using nonfree_row F a j hj k
  apply eq_at_of_recurs F a hv hw _ i
  intro l
  exact congrFun (congrFun (hF.trans (free_rows F a).symm) l) k

/-- A matrix of integers with independent rational rows has a nonzero
maximal minor over the integers. This gives the input to the Cramer step. -/
theorem exists_nonzero_minor_of_row_injective {ι : Type uι} {κ : Type uκ}
    [Fintype ι] [DecidableEq ι] [Fintype κ] (C : Matrix ι κ ℤ)
    (hC : Function.Injective fun v : ι → ℚ => v ᵥ* C.map (Int.castRingHom ℚ)) :
    ∃ I : ι → κ, (C.submatrix id I).det ≠ 0 := by
  classical
  let M := C.map (Int.castRingHom ℚ)
  have hrow : LinearIndependent ℚ M.row := Matrix.vecMul_injective_iff.mp hC
  obtain ⟨σ, f, hf, hspan, hind⟩ := exists_linearIndependent' ℚ M.col
  let _ : Fintype σ := Fintype.ofInjective f hf
  have hcard : Fintype.card σ = Fintype.card ι := by
    rw [← finrank_span_eq_card hind, hspan, finrank_span_range_col, hrow.rank_matrix]
  let e : ι ≃ σ := Fintype.equivOfCardEq hcard.symm
  let I := f ∘ e
  have hcols : LinearIndependent ℚ (M.submatrix id I).col := hind.comp e e.injective
  have hu : IsUnit (M.submatrix id I) :=
    Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hcols)
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  refine ⟨I, fun h => hdet ?_⟩
  exact ((Int.castRingHom ℚ).map_det_submatrix C id I).symm.trans
    (by rw [h, map_zero])

/-- The complete finite representation. One array works for all moduli and
all rows satisfying the same triangular constraints. -/
theorem exists_triangular_array
    (ha : ∀ i, i ∉ F → ∀ j, j < i → |a i j| ≤ 1) :
    ∃ W : Matrix (Fin m) (↥F) ℤ,
      W.submatrix (fun i : ↥F => i.val) id = 1 ∧
      (∀ i, i ∉ F → ∀ k, W i k = ∑ j ∈ Finset.Iio i, a i j * W j k) ∧
      (∀ W' : Matrix (Fin m) (↥F) ℤ,
        W'.submatrix (fun i : ↥F => i.val) id = 1 →
        (∀ i, i ∉ F → ∀ k, W' i k = ∑ j ∈ Finset.Iio i, a i j * W' j k) → W' = W) ∧
      (∀ i k, |W i k| ≤ (2 : ℤ) ^ m) ∧
      (∀ q : ℕ, ∀ v : Fin m → ZMod q,
        (∀ i, i ∉ F → v i = ∑ j ∈ Finset.Iio i, (a i j : ZMod q) * v j) →
        v = (fun k : ↥F => v k.val) ᵥ* (W.map (Int.castRingHom (ZMod q)))ᵀ ∧
        ((∃ y : Fin m → ZMod q, v ⬝ᵥ y = 1) →
          ∃ z : ↥F → ZMod q, (fun k : ↥F => v k.val) ⬝ᵥ z = 1) ∧
        (∀ (l : ℕ) (A : Matrix (Fin m) (Fin l) ℤ),
          v ᵥ* A.map (Int.castRingHom (ZMod q)) =
            (fun k : ↥F => v k.val) ᵥ* (Wᵀ * A).map (Int.castRingHom (ZMod q)))) ∧
      (∀ (l : ℕ) (A : Matrix (Fin m) (Fin l) ℤ), (∀ i j, |A i j| ≤ 1) →
        ∀ k j, |(Wᵀ * A) k j| ≤ (2 : ℤ) ^ m - 1) ∧
      (∀ (l : ℕ) (A : Matrix (Fin m) (Fin l) ℤ),
        (Function.Injective fun v : Fin m → ℚ => v ᵥ* A.map (Int.castRingHom ℚ)) →
        (Function.Injective fun g : ↥F → ℚ => g ᵥ* (Wᵀ * A).map (Int.castRingHom ℚ)) ∧
        ∃ I : ↥F → Fin l, ((Wᵀ * A).submatrix id I).det ≠ 0) := by
  refine ⟨Z F a, free_rows F a, ?_, eq_Z_of_rows F a, abs_entry_le_pow F a ha, ?_, ?_, ?_⟩
  · intro i hi k
    exact (nonfree_row F a i hi k).trans (sum_earlier i (fun j => a i j * Z F a j k))
  · intro q v hv
    have h : Recurs F a v := by
      intro i hi
      exact (hv i hi).trans (sum_earlier i (fun j => (a i j : ZMod q) * v j)).symm
    exact ⟨represent_mod F a q v h, primitive_free F a v h, fun _ A => vecMul_projected F a A v h⟩
  · intro l A hA
    exact abs_projected_entry_le F a A ha hA
  · intro l A hA
    have hinj := projected_injective F a ℚ A hA
    exact ⟨hinj, exists_nonzero_minor_of_row_injective _ hinj⟩

#print axioms exists_nonzero_minor_of_row_injective
#print axioms exists_triangular_array

end FiniteMath.Review.ExpansionIndex.Triangular
