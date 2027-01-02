module

public import Review.DiagonalExpansionProof.Eval
public import Review.DiagonalExpansionProof.Tail
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # The determinant

With μ_l the squared singular values, -½ tr B(z) = Σ_l μ_l z^2 / (1 - μ_l z^2), so the solution of z G' = -½ tr(B) G is
det(1 - z^2 T T^t)^(-1/2). -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalExpansion
open Finset
open scoped Nat Classical

variable {n : ℕ}

/-- μ z^2 / (1 - μ z^2). -/
def tl (a : ℝ) : PowerSeries ℝ := PowerSeries.mk fun k => if k = 0 ∨ Odd k then 0 else a ^ (k / 2)

/-- 1 - μ z^2. -/
def fl (a : ℝ) : PowerSeries ℝ := 1 - a • PowerSeries.X ^ 2

theorem tl_mul (a : ℝ) : tl a * fl a = a • PowerSeries.X ^ 2 := by
  ext k
  rw [fl, mul_sub, mul_one, map_sub, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, tl, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp
  · have e : k + 1 + 1 + 1 - 2 = k + 1 := by omega
    have o : Odd (k + 1 + 1 + 1) ↔ Odd (k + 1) := by simp [Nat.odd_iff]; omega
    rw [e, if_pos (show 2 ≤ k + 1 + 1 + 1 by omega)]
    by_cases h : Odd (k + 1)
    · simp [h, o.2 h]
    · have h2 : (k + 1 + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
      rw [if_neg (not_or.mpr ⟨by omega, mt o.1 h⟩), if_neg (not_or.mpr ⟨by omega, h⟩), if_neg (by omega), h2, pow_succ]; ring

theorem D_fl (a : ℝ) : D (fl a) = -((2 : ℝ) • (a • PowerSeries.X ^ 2)) := by
  ext k
  simp only [coeff_D, fl, map_sub, map_neg, map_smul, PowerSeries.coeff_X_pow, PowerSeries.coeff_one, smul_eq_mul]
  rcases k with _ | _ | _ | k <;> simp

/-- Traces of powers through the singular values. -/
theorem trace_pow {T : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → Fin n → ℝ} {μ : Fin n → ℝ}
    (v2 : ∀ i j, ∑ l, v l i * v l j = if i = j then 1 else 0) (v1 : ∀ l l', ∑ j, v l j * v l' j = if l = l' then 1 else 0)
    (tv : ∀ l j, ∑ i, T i j * ∑ k, T i k * v l k = μ l * v l j) (j : ℕ) :
    ((T.transpose * T) ^ j).trace = ∑ l, μ l ^ j := by
  have h1 : ∀ l i, ∑ k, (T.transpose * T) i k * v l k = μ l * v l i := by
    intro l i
    rw [← tv]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  have h2 : ∀ j l i, ∑ k, ((T.transpose * T) ^ j) i k * v l k = μ l ^ j * v l i := by
    intro j
    induction j with
    | zero => intro l i; simp [Matrix.one_apply]
    | succ j ih =>
      intro l i
      simp only [pow_succ (T.transpose * T), Matrix.mul_apply (M := (T.transpose * T) ^ j), sum_mul]
      rw [sum_comm]
      have : ∀ y, ∑ x, ((T.transpose * T) ^ j) i y * (T.transpose * T) y x * v l x = ((T.transpose * T) ^ j) i y * (μ l * v l y) := by
        intro y; rw [← h1, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [sum_congr rfl fun y _ => this y]
      calc _ = μ l * ∑ y, ((T.transpose * T) ^ j) i y * v l y := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [ih, pow_succ]; ring
  rw [Matrix.trace]
  have h3 : ∀ i, ((T.transpose * T) ^ j).diag i = ∑ l, (∑ k, ((T.transpose * T) ^ j) i k * v l k) * v l i := by
    intro i
    simp only [sum_mul]
    rw [sum_comm]
    have : ∀ k, ∑ l, ((T.transpose * T) ^ j) i k * v l k * v l i = ((T.transpose * T) ^ j) i k * if k = i then 1 else 0 := by
      intro k; rw [← v2, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [sum_congr rfl fun k _ => this k]; simp
  rw [sum_congr rfl fun i _ => h3 i, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [h2]
  calc _ = μ l ^ j * ∑ i, v l i * v l i := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [v1]; simp

theorem blk_sq (T : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    blk T ^ (2 * j) = Matrix.fromBlocks ((T * T.transpose) ^ j) 0 0 ((T.transpose * T) ^ j) := by
  rw [pow_mul]
  have : blk T ^ 2 = Matrix.fromBlocks (T * T.transpose) 0 0 (T.transpose * T) := by
    rw [sq, blk, Matrix.fromBlocks_multiply]; simp
  rw [this]
  induction j with
  | zero => simp [Matrix.fromBlocks_one]
  | succ j ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]

theorem trace_other (T : Matrix (Fin n) (Fin n) ℝ) {j : ℕ} (hj : j ≠ 0) :
    ((T * T.transpose) ^ j).trace = ((T.transpose * T) ^ j).trace := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have h : ∀ i, (T * T.transpose) ^ i * T = T * (T.transpose * T) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Matrix.mul_assoc, ih, pow_succ']; simp only [Matrix.mul_assoc]
  rw [Nat.succ_eq_add_one, pow_succ, ← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.trace_mul_comm, pow_succ, Matrix.mul_assoc]

/-- -½ tr B = Σ_l μ_l z^2 / (1 - μ_l z^2). -/
theorem tg_eq {T : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → Fin n → ℝ} {μ : Fin n → ℝ}
    (v2 : ∀ i j, ∑ l, v l i * v l j = if i = j then 1 else 0) (v1 : ∀ l l', ∑ j, v l j * v l' j = if l = l' then 1 else 0)
    (tv : ∀ l j, ∑ i, T i j * ∑ k, T i k * v l k = μ l * v l j) : tg (blk T) = ∑ l, tl (μ l) := by
  ext k
  rw [tg, map_smul, map_sum, map_sum]
  simp only [B, PowerSeries.coeff_mk, tl]
  by_cases h0 : k = 0
  · simp [h0]
  simp only [h0, if_false, false_or, sum_neg_distrib]
  have e : ∑ a, ((-blk T) ^ k) a a = ((-blk T) ^ k).trace := rfl
  rw [e]
  rcases Nat.even_or_odd k with h | h
  · obtain ⟨j, hj⟩ := h
    have hj' : k = 2 * j := by omega
    have no : ¬ Odd k := by rw [Nat.not_odd_iff_even]; exact ⟨j, hj⟩
    simp only [no, if_false]
    rw [Even.neg_pow ⟨j, hj⟩, hj', blk_sq, Matrix.trace_fromBlocks, trace_other T (by omega), trace_pow v2 v1 tv]
    rw [show 2 * j / 2 = j by omega, smul_eq_mul]; ring
  · simp only [h, if_true, sum_const_zero]
    obtain ⟨j, hj⟩ := h
    have : (blk T ^ k).trace = 0 := by
      rw [hj, pow_succ, blk_sq, blk, Matrix.fromBlocks_multiply, Matrix.trace_fromBlocks]; simp
    rw [neg_pow, Odd.neg_one_pow ⟨j, hj⟩, neg_one_mul, Matrix.trace_neg, this]; simp

/-- G^2 ∏ (1 - μ_l z^2) = 1. -/
theorem G_sq {G : PowerSeries ℝ} (G0 : PowerSeries.coeff 0 G = 1) {μ : Fin n → ℝ} (hG : D G = (∑ l, tl (μ l)) * G) :
    G * G * ∏ l, fl (μ l) = 1 := by
  have h1 : ∀ s : Finset (Fin n), D (∏ l ∈ s, fl (μ l)) = -((2 : ℝ) • ((∑ l ∈ s, tl (μ l)) * ∏ l ∈ s, fl (μ l))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, D_mul, ih, D_fl, ← tl_mul]
      simp only [two_smul]; ring
  refine eq_one_of_D ?_ ?_
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff] at G0 ⊢
    rw [map_mul, map_mul, G0, map_prod]; simp [fl, PowerSeries.constantCoeff_smul]
  · rw [D_mul, D_mul, hG, h1]; simp only [two_smul]; ring

/-- The determinant through the singular values. -/
theorem det_eq {T : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → Fin n → ℝ} {μ : Fin n → ℝ}
    (v1 : ∀ l l', ∑ j, v l j * v l' j = if l = l' then 1 else 0)
    (tv : ∀ l j, ∑ i, T i j * ∑ k, T i k * v l k = μ l * v l j) (z : ℝ) :
    (1 - z ^ 2 • (T * T.transpose)).det = ∏ l, (1 - z ^ 2 * μ l) := by
  have h0 : (1 - z ^ 2 • (T * T.transpose)).det = (1 - z ^ 2 • (T.transpose * T)).det := by
    have := Matrix.det_one_sub_mul_comm (z ^ 2 • T) T.transpose
    rw [Matrix.smul_mul, Matrix.mul_smul] at this; exact this
  set U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j l => v l j with hU
  have u1 : U.transpose * U = 1 := by
    ext l l'; rw [Matrix.mul_apply, Matrix.one_apply, ← v1]; rfl
  have u2 : (1 - z ^ 2 • (T.transpose * T)) * U = U * Matrix.diagonal fun l => 1 - z ^ 2 * μ l := by
    ext j l
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.mul_apply]
    have : ∑ k, (T.transpose * T) j k * U k l = μ l * v l j := by
      rw [← tv]
      simp only [hU, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
    rw [this, hU]; simp only [Matrix.of_apply, smul_eq_mul]; ring
  have d1 : U.det * U.det = 1 := by
    have := congrArg Matrix.det u1
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have d2 := congrArg Matrix.det u2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at d2
  rw [h0]
  have : U.det ≠ 0 := fun h => by rw [h] at d1; simp at d1
  exact mul_left_cancel₀ this d2

end DiagonalExpansion
