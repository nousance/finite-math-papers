module

public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
The pivot used to expose a short modular relation in Paper 1.
Maximizing the p-adic norm of a minor gives coefficients integral at p.
The remaining rows can be arbitrary. In particular the pivot and the
coefficients can be chosen before any entries of those rows are known.
-/

namespace IntegralPivot

open Matrix Finset

variable {I J K : Type*} [Fintype I] [DecidableEq I]
variable (p : ℕ) [hp : Fact p.Prime]

theorem denominator {x : ℚ} (hx : padicNorm p x ≤ 1) : ¬ p ∣ x.den := by
  intro h
  have a : padicNorm p (x.num : ℚ) < 1 := by
    rw [← Rat.mul_den_eq_num, padicNorm.mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) hx)
      ((padicNorm.nat_lt_one_iff _).mpr h)
  have b : p ∣ Nat.gcd x.num.natAbs x.den :=
    Nat.dvd_gcd (Int.natCast_dvd.mp ((padicNorm.int_lt_one_iff _).mp a)) h
  rw [x.reduced.gcd_eq_one] at b
  exact hp.out.not_dvd_one b

def block (A : Matrix I J ℚ) (f : I → J) : Matrix I I ℚ :=
  A.submatrix id f

omit [Fintype I] in
theorem replaceCol (A : Matrix I J ℚ) (f : I → J) (i : I) (j : J) :
    (block A f).updateCol i (fun a => A a j) = block A (Function.update f i j) := by
  ext a b
  by_cases hb : b = i <;> simp [block, hb]

omit [DecidableEq I] in
theorem shift (x y : I → ℚ) (hx : ∀ i, padicNorm p (x i) ≤ 1)
    (hy : ∀ i, padicNorm p (y i) ≤ 1) :
    padicNorm p (x ⬝ᵥ y) ≤ 1 := by
  apply padicNorm.sum_le' _ zero_le_one
  intro i _
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (hx i)).trans (hy i)

variable [Fintype J]

/-- Choose a nonsingular minor using the exposed rows alone. Its inverse
times the full exposed rectangle has p-integral coefficients. -/
theorem choose (A : Matrix I J ℚ) (hA : ∃ f : I → J, (block A f).det ≠ 0) :
    ∃ (f : I → J) (T : Matrix I J ℚ), Function.Injective f ∧
      (block A f).det ≠ 0 ∧ block A f * T = A ∧
      ∀ i j, padicNorm p (T i j) ≤ 1 := by
  classical
  obtain ⟨g, hg⟩ := hA
  obtain ⟨f, _, hmax⟩ := univ.exists_max_image
    (fun f => padicNorm p (block A f).det) ⟨g, mem_univ g⟩
  have hpos : 0 < padicNorm p (block A f).det :=
    lt_of_lt_of_le (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.ne_zero hg).symm)
      (hmax g (mem_univ g))
  have hn : (block A f).det ≠ 0 := by
    intro h
    rw [h, padicNorm.zero] at hpos
    exact lt_irrefl _ hpos
  have hf : Function.Injective f := by
    intro i j h
    by_contra ne
    apply hn
    exact det_zero_of_column_eq ne (by intro k; simp [block, h])
  let P := block A f
  let col (j : J) : I → ℚ := fun a => A a j
  let T : Matrix I J ℚ := Matrix.of fun i j => (P.det⁻¹ • P.cramer (col j)) i
  refine ⟨f, T, hf, hn, ?_, ?_⟩
  · ext i j
    change (P *ᵥ P.det⁻¹ • P.cramer (col j)) i = col j i
    rw [mulVec_smul, mulVec_cramer, inv_smul_smul₀ hn]
  · intro i j
    change padicNorm p ((P.det⁻¹ • P.cramer (col j)) i) ≤ 1
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, padicNorm.div, div_le_one₀ hpos]
    rw [Matrix.cramer_apply]
    change padicNorm p ((block A f).updateCol i (fun a => A a j)).det ≤ _
    rw [replaceCol]
    exact hmax _ (mem_univ _)

variable [Fintype K]

omit [Fintype J] [DecidableEq I] [Fintype K] in
/-- After the pivot columns are known, every offset in the remaining
rectangle still has denominator prime to p. -/
theorem offset (D : Matrix K I ℤ) (T : Matrix I J ℚ)
    (hT : ∀ i j, padicNorm p (T i j) ≤ 1) (b : K) (j : J) :
    ¬ p ∣ ((D.map (fun z => (z : ℚ)) * T) b j).den := by
  apply denominator
  exact shift p (fun i => (D b i : ℚ)) (fun i => T i j)
    (fun _ => padicNorm.of_int _) (fun i => hT i j)

omit [Fintype J] [DecidableEq I] [Fintype K] in
/-- Iteration is allowed. Both the old shifts and the newly exposed columns
can be rational, and the new shifts are still integral at p. -/
theorem iterate (D : Matrix K I ℚ) (T : Matrix I J ℚ) (X : Matrix K J ℚ)
    (hD : ∀ b i, padicNorm p (D b i) ≤ 1)
    (hT : ∀ i j, padicNorm p (T i j) ≤ 1)
    (hX : ∀ b j, padicNorm p (X b j) ≤ 1) (b : K) (j : J) :
    padicNorm p ((X - D * T) b j) ≤ 1 ∧ ¬ p ∣ ((X - D * T) b j).den := by
  suffices h : padicNorm p ((X - D * T) b j) ≤ 1 from ⟨h, denominator p h⟩
  rw [Matrix.sub_apply, sub_eq_add_neg]
  apply padicNorm.nonarchimedean.trans
  rw [padicNorm.neg]
  exact max_le (hX b j) (shift p (D b) (fun i => T i j) (hD b) (fun i => hT i j))

omit [Fintype J] in
/-- Every nonzero row relation on the block array with rows [P A] and
[D X] restricts to a nonzero relation on the residual rectangle. -/
theorem residual (P : Matrix I I ℚ) (A T : Matrix I J ℚ)
    (D : Matrix K I ℚ) (X : Matrix K J ℚ) (hP : P.det ≠ 0) (hA : P * T = A)
    (a : I → ℚ) (b : K → ℚ) (nz : a ≠ 0 ∨ b ≠ 0)
    (left : a ᵥ* P + b ᵥ* D = 0) (right : a ᵥ* A + b ᵥ* X = 0) :
    b ≠ 0 ∧ b ᵥ* (X - D * T) = 0 := by
  constructor
  · intro hb
    apply nz.resolve_right (not_not.mpr hb)
    apply Matrix.vecMul_injective_of_isUnit
      (P.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hP))
    simpa [hb] using left
  · have h := congrArg (fun v => v ᵥ* T) left
    simp only [add_vecMul, vecMul_vecMul, hA, zero_vecMul] at h
    have hx := add_left_cancel (right.trans h.symm)
    rw [vecMul_sub, hx, sub_self]

omit [Fintype J] in
/-- A relation on the residual lifts by adding coefficients only on the
eliminated rows. The vector on the retained rows stays unchanged. -/
theorem extend (P : Matrix I I ℚ) (A T : Matrix I J ℚ)
    (D : Matrix K I ℚ) (X : Matrix K J ℚ) (hP : P.det ≠ 0) (hA : P * T = A)
    (b : K → ℚ) (h : b ᵥ* (X - D * T) = 0) :
    ∃ a : I → ℚ, a ᵥ* P + b ᵥ* D = 0 ∧ a ᵥ* A + b ᵥ* X = 0 := by
  let a := -((b ᵥ* D) ᵥ* P⁻¹)
  have ha : a ᵥ* P = -(b ᵥ* D) := by
    dsimp only [a]
    rw [neg_vecMul, vecMul_vecMul, P.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hP), vecMul_one]
  refine ⟨a, by rw [ha, neg_add_cancel], ?_⟩
  rw [vecMul_sub, sub_eq_zero] at h
  rw [← hA, ← vecMul_vecMul, ha, neg_vecMul, vecMul_vecMul, h, neg_add_cancel]

end IntegralPivot
