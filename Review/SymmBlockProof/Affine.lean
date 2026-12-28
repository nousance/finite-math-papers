module

public import Review.SymmBlockProof.Cubes
public import Review.SymmBiasProof.Law
public import Review.SymmBiasProof.Schur
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # An affine map on many binary inputs -/

noncomputable section
namespace FiniteMath.SymmBlock
open Finset Module Matrix
open scoped Classical

variable {d n : ℕ}

/-- The inputs on which `x B + b` is binary. -/
def good (B : Matrix (Fin d) (Fin n) ℚ) (b : Fin n → ℚ) : Finset (Fin d → Bool) :=
  univ.filter fun x => ∀ k, (val x ᵥ* B + b) k = 0 ∨ (val x ᵥ* B + b) k = 1

/-- Two disjoint sets of `m` rows with invertible minors on the same `m` columns. -/
def Twin (B : Matrix (Fin d) (Fin n) ℚ) (m : ℕ) (r₁ r₂ : Fin m → Fin d) (c : Fin m → Fin n) : Prop :=
  Function.Injective (Sum.elim r₁ r₂) ∧ (B.submatrix r₁ c).det ≠ 0 ∧ (B.submatrix r₂ c).det ≠ 0

theorem twin_size {B : Matrix (Fin d) (Fin n) ℚ} {m : ℕ} {r₁ r₂ : Fin m → Fin d} {c : Fin m → Fin n}
    (h : Twin B m r₁ r₂ c) : 2*m ≤ d := by
  have := Fintype.card_le_of_injective _ h.1
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

theorem exists_max_twin (B : Matrix (Fin d) (Fin n) ℚ) : ∃ m r₁ r₂ c, Twin B m r₁ r₂ c ∧
    ∀ r₁' r₂' c', ¬ Twin B (m+1) r₁' r₂' c' := by
  let P : ℕ → Prop := fun m => ∃ r₁ r₂ c, Twin B m r₁ r₂ c
  have p0 : P 0 := ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun a => by
    rcases a with a | a <;> exact a.elim0, by simp, by simp⟩
  have hs : P (Nat.findGreatest P d) := Nat.findGreatest_spec (Nat.zero_le _) p0
  obtain ⟨r₁, r₂, c, h⟩ := hs
  refine ⟨_, r₁, r₂, c, h, fun r₁' r₂' c' h' => ?_⟩
  have := twin_size h'
  have := Nat.le_findGreatest (P := P) (by omega : Nat.findGreatest P d + 1 ≤ d) ⟨_, _, _, h'⟩
  omega

theorem binary_card {m : ℕ} : ((Fintype.piFinset fun _ : Fin m => ({0, 1} : Finset ℚ))).card = 2^m := by
  rw [Fintype.card_piFinset, prod_const, card_pair zero_ne_one, card_univ, Fintype.card_fin]

/-- Freezing the other input bits. -/
theorem good_twin {B : Matrix (Fin d) (Fin n) ℚ} {b : Fin n → ℚ} {m : ℕ} {r₁ r₂ : Fin m → Fin d}
    {c : Fin m → Fin n} (h : Twin B m r₁ r₂ c) :
    ((good B b).card:ℝ)^2 ≤ (2:ℝ)^(2*(d-2*m)) * 12^m := by
  let R : Finset (Fin d) := univ.image (Sum.elim r₁ r₂)
  have hR : R.card = 2*m := by
    rw [card_image_of_injective _ h.1, card_univ, Fintype.card_sum, Fintype.card_fin]; ring
  let f₁ : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) := (B.submatrix r₁ c).vecMulLinear
  let f₂ : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) := (B.submatrix r₂ c).vecMulLinear
  have i₁ : Function.Injective f₁ :=
    vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h.2.1))
  have i₂ : Function.Injective f₂ :=
    vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h.2.2))
  let N := Nat.sqrt (12^m)
  have fib : ∀ a : {i // i ∉ R} → Bool,
      ((good B b).filter fun x => (fun i : {i // i ∉ R} => x i) = a).card ≤ N := by
    intro a
    rw [Nat.le_sqrt']
    let e : Fin m → ℚ := fun k => (∑ i : {i // i ∉ R}, (if a i then 1 else 0) * B i (c k)) + b (c k)
    refine le_trans (Nat.pow_le_pow_left ?_ 2) ((two_cubes f₁ f₂ i₁ i₂ e
      (Fintype.piFinset fun _ : Fin m => ({0, 1} : Finset ℚ)) (by rw [binary_card, Fintype.card_fin])).trans
      (by rw [Fintype.card_fin]))
    refine card_le_card_of_injOn (fun x => (fun k => x (r₁ k), fun k => x (r₂ k))) ?_ ?_
    · intro x hx
      simp only [good, mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
      refine Fintype.mem_piFinset.2 fun k => ?_
      have e1 : (f₁ (val fun k => x (r₁ k)) + f₂ (val fun k => x (r₂ k)) + e) k =
          (val x ᵥ* B + b) (c k) := by
        have s1 : (val x ᵥ* B) (c k) = ∑ i, val x i * B i (c k) := rfl
        have s2 : ∑ i, val x i * B i (c k) = (∑ i ∈ R, val x i * B i (c k)) +
            ∑ i : {i // i ∉ R}, val x i * B i (c k) := by
          rw [← sum_add_sum_compl R]
          congr 1
          rw [← sum_coe_sort (Rᶜ) (fun i => val x i * B i (c k))]
          exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun i => mem_compl) _ _ fun _ => rfl
        have s3 : ∑ i ∈ R, val x i * B i (c k) =
            (∑ j, val x (r₁ j) * B (r₁ j) (c k)) + ∑ j, val x (r₂ j) * B (r₂ j) (c k) := by
          rw [sum_image (fun i _ j _ hij => h.1 hij), Fintype.sum_sum_type]; rfl
        rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, s1, s2, s3]
        have s4 : ∑ i : {i // i ∉ R}, val x i * B i (c k) =
            ∑ i : {i // i ∉ R}, (if a i then 1 else 0) * B i (c k) := by
          refine sum_congr rfl fun i _ => ?_
          rw [← congrFun hx.2 i]; rfl
        rw [s4]
        change (∑ j, val x (r₁ j) * B (r₁ j) (c k)) + (∑ j, val x (r₂ j) * B (r₂ j) (c k)) + (_ + _) = _
        ring
      rw [e1]
      simpa using hx.1 (c k)
    · intro x hx y hy hxy
      simp only [mem_coe, mem_filter] at hx hy
      simp only [Prod.mk.injEq] at hxy
      funext i
      by_cases hi : i ∈ R
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hi
        rcases j with j | j
        · exact congrFun hxy.1 j
        · exact congrFun hxy.2 j
      · exact congrFun (hx.2.trans hy.2.symm) ⟨i, hi⟩
  have tot : (good B b).card ≤ 2^(d-2*m) * N := by
    rw [card_eq_sum_card_fiberwise (f := fun x (i : {i // i ∉ R}) => x i) (t := univ)
      (fun _ _ => mem_univ _)]
    refine (sum_le_card_nsmul _ _ N fun a _ => fib a).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_coe, hR]
  have hN : (N:ℝ)^2 ≤ 12^m := by exact_mod_cast Nat.sqrt_le' (12^m)
  calc ((good B b).card:ℝ)^2 ≤ ((2:ℝ)^(d-2*m) * N)^2 := by
        have : ((good B b).card:ℝ) ≤ (2:ℝ)^(d-2*m) * N := by exact_mod_cast tot
        gcongr
    _ = (2:ℝ)^(2*(d-2*m)) * (N:ℝ)^2 := by rw [mul_pow, ← pow_mul, mul_comm (d-2*m) 2]
    _ ≤ _ := by gcongr

/-- The twin minors are small: `m ≤ 5 z`. -/
theorem twin_le {B : Matrix (Fin d) (Fin n) ℚ} {b : Fin n → ℚ} {m : ℕ} {r₁ r₂ : Fin m → Fin d}
    {c : Fin m → Fin n} (h : Twin B m r₁ r₂ c) {z : ℝ}
    (hz : (2:ℝ)^((d:ℝ)-z) ≤ (good B b).card) : (m:ℝ) ≤ 5*z := by
  have g := good_twin (b := b) h
  have s := twin_size h
  have h1 : ((2:ℝ)^((d:ℝ)-z))^2 ≤ (2:ℝ)^(2*(d-2*m)) * 12^m := le_trans (by gcongr) g
  by_contra hcon
  push Not at hcon
  have h2 : (12:ℝ)^m * 2^((2/5:ℝ)*m) ≤ 16^m := by
    have e : (2:ℝ)^((2/5:ℝ)*m) = ((2:ℝ)^(2/5:ℝ))^m := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [e, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have : (2:ℝ)^(2/5:ℝ) ≤ 4/3 := by
      have : (2:ℝ)^(2/5:ℝ) = ((2:ℝ)^2)^(1/5:ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [this]
      refine (Real.rpow_le_rpow (by norm_num) (by norm_num : (2:ℝ)^2 ≤ (4/3)^5) (by norm_num)).trans ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have h3 : (2:ℝ)^(2*(d-2*m)) * 16^m = 2^(2*d) := by
    rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
  have h4 : ((2:ℝ)^((d:ℝ)-z))^2 * 2^((2/5:ℝ)*m) ≤ 2^(2*d) := by
    rw [← h3]
    calc _ ≤ ((2:ℝ)^(2*(d-2*m)) * 12^m) * 2^((2/5:ℝ)*m) := by gcongr
      _ = (2:ℝ)^(2*(d-2*m)) * (12^m * 2^((2/5:ℝ)*m)) := by ring
      _ ≤ _ := by gcongr
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
    ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff (by norm_num)] at h4
  push_cast at h4
  linarith

/-- The residual of all columns against the chosen minor on the rows `r`. -/
def residual {m : ℕ} (B : Matrix (Fin d) (Fin n) ℚ) (r : Fin m → Fin d) (c : Fin m → Fin n) :
    Matrix (Fin d) (Fin n) ℚ :=
  B - B.submatrix id c * (B.submatrix r c)⁻¹ * B.submatrix r id

/-- A nonzero residual enlarges the minor. -/
theorem enlarge {m : ℕ} {B : Matrix (Fin d) (Fin n) ℚ} {r : Fin m → Fin d} {c : Fin m → Fin n}
    (h : (B.submatrix r c).det ≠ 0) {i : Fin d} {k : Fin n} (hr : residual B r c i k ≠ 0) :
    (B.submatrix (Fin.snoc r i : Fin (m+1) → Fin d) (Fin.snoc c k : Fin (m+1) → Fin n)).det ≠ 0 := by
  let e : Fin m ⊕ Fin 1 ≃ Fin (m+1) := finSumFinEquiv
  have he0 : ∀ i, e (Sum.inl i) = i.castSucc := fun i => Fin.ext rfl
  have he1 : ∀ i, e (Sum.inr i) = Fin.last m := fun i => Fin.ext (by simp [e])
  have hb : (B.submatrix (Fin.snoc r i : Fin (m+1) → Fin d) (Fin.snoc c k : Fin (m+1) → Fin n)).submatrix e e =
      fromBlocks (B.submatrix r c) (B.submatrix r fun _ => k) (B.submatrix (fun _ => i) c)
        (B.submatrix (fun _ => i) fun _ => k) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [submatrix_apply, he0, he1, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Fin.snoc_castSucc, Fin.snoc_last]
  rw [← det_submatrix_equiv_self e, hb]
  have := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  have := this.invertible
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  refine mul_ne_zero h ?_
  rw [det_fin_one]
  exact hr

/-- A column of the chosen set has no residual. -/
theorem residual_self {m : ℕ} {B : Matrix (Fin d) (Fin n) ℚ} {r : Fin m → Fin d} {c : Fin m → Fin n}
    (h : (B.submatrix r c).det ≠ 0) (i : Fin d) (k : Fin m) : residual B r c i (c k) = 0 := by
  have e : (B.submatrix r c)⁻¹ * B.submatrix r c = 1 :=
    nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h)
  have : (B.submatrix id c * (B.submatrix r c)⁻¹ * B.submatrix r id) i (c k) = B i (c k) := by
    have h1 : (B.submatrix id c * (B.submatrix r c)⁻¹ * B.submatrix r id) i (c k) =
        (B.submatrix id c * (B.submatrix r c)⁻¹ * B.submatrix r c) i k := rfl
    rw [h1, Matrix.mul_assoc, e, Matrix.mul_one]; rfl
  rw [residual, Matrix.sub_apply, this, sub_self]

end FiniteMath.SymmBlock
