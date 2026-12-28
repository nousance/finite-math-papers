module

public import Review.MarginSquareProof.Seed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # The circulant pattern of the off-diagonal blocks -/

noncomputable section
namespace MarginSquare
open Finset
open scoped Classical

/-- Ones where j - i modulo 7s + 1 lies in 2, ..., 3s + 1. -/
def circ (s : ℕ) (i j : Fin (7 * s + 1)) : ℤ :=
  if 2 ≤ (j - i).val ∧ (j - i).val ≤ 3 * s + 1 then 1 else 0

lemma window (s : ℕ) : ∑ d : Fin (7 * s + 1), (if 2 ≤ d.val ∧ d.val ≤ 3 * s + 1 then (1 : ℤ) else 0) = 3 * s := by
  rw [Fin.sum_univ_eq_sum_range (fun d => if 2 ≤ d ∧ d ≤ 3 * s + 1 then (1 : ℤ) else 0), ← sum_filter]
  have : (range (7 * s + 1)).filter (fun d => 2 ≤ d ∧ d ≤ 3 * s + 1) = Ico 2 (3 * s + 2) := by
    ext d; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, sum_const, Nat.card_Ico]; simp

lemma circ_row (s : ℕ) (i : Fin (7 * s + 1)) : ∑ j, circ s i j = 3 * s := by
  rw [← window s]
  exact (Equiv.subRight i).sum_comp (fun d : Fin (7 * s + 1) => if 2 ≤ d.val ∧ d.val ≤ 3 * s + 1 then (1 : ℤ) else 0)

lemma circ_col (s : ℕ) (j : Fin (7 * s + 1)) : ∑ i, circ s i j = 3 * s := by
  rw [← window s]
  exact (Equiv.subLeft j).sum_comp (fun d : Fin (7 * s + 1) => if 2 ≤ d.val ∧ d.val ≤ 3 * s + 1 then (1 : ℤ) else 0)

lemma circ_bits (s : ℕ) (i j : Fin (7 * s + 1)) : circ s i j = 0 ∨ circ s i j = 1 := by
  unfold circ; split_ifs <;> simp

lemma circ_diag (s : ℕ) (i : Fin (7 * s + 1)) : circ s i i = 0 := by simp [circ]

lemma circ_next (s : ℕ) {i j : Fin (7 * s + 1)} (h : j.val = i.val + 1) : circ s i j = 0 := by
  have hj := j.isLt
  have : (j - i).val = 1 := by
    rw [Fin.sub_def]; simp only
    rw [show 7 * s + 1 - i.val + j.val = 1 + (7 * s + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp [circ, this]

lemma circ_prev (s : ℕ) {i j : Fin (7 * s + 1)} (h : i.val = j.val + 1) : circ s i j = 0 := by
  have hj := i.isLt
  have : (j - i).val = 7 * s := by
    rw [Fin.sub_def]; simp only
    rw [show 7 * s + 1 - i.val + j.val = 7 * s by omega, Nat.mod_eq_of_lt (by omega)]
  unfold circ; rw [this, ite_eq_right]; omega

/-- The matrix 6 + 14 Q is invertible, by reduction modulo seven. -/
lemma circ_kernel (s : ℕ) (S : Fin (7 * s + 1) → ℝ)
    (h : ∀ i, 6 * S i + 14 * ∑ j, (circ s i j : ℝ) * S j = 0) : S = 0 := by
  let A : Matrix (Fin (7 * s + 1)) (Fin (7 * s + 1)) ℤ := fun i j => (if i = j then 3 else 0) + 7 * circ s i j
  have d : A.det ≠ 0 := by
    intro e
    have e2 := congrArg (Int.castRingHom (ZMod 7)) e
    rw [RingHom.map_det, map_zero] at e2
    have : (Int.castRingHom (ZMod 7)).mapMatrix A = Matrix.diagonal fun _ => (3 : ZMod 7) := by
      funext i j
      have h7 : (Int.castRingHom (ZMod 7)) 7 = 0 := by decide
      change (Int.castRingHom (ZMod 7)) ((if i = j then 3 else 0) + 7 * circ s i j) = _
      rw [map_add, map_mul, h7, zero_mul, add_zero, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [this, Matrix.det_diagonal, prod_const] at e2
    have h1 : (3 : ZMod 7) * 5 = 1 := by decide
    have h2 := congrArg (· * (5 : ZMod 7) ^ #(univ : Finset (Fin (7 * s + 1)))) e2
    simp only [← mul_pow, h1, one_pow, zero_mul] at h2
    exact absurd h2 (by decide)
  have d' : (A.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have := (Int.castRingHom ℝ).map_det A
    intro e
    rw [show (A.map (Int.cast : ℤ → ℝ)) = (Int.castRingHom ℝ).mapMatrix A from rfl, ← this] at e
    exact d (Int.cast_eq_zero.1 e)
  by_contra S0
  apply d'
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨S, S0, ?_⟩
  funext i
  have := h i
  change ∑ j, (((if i = j then 3 else 0) + 7 * circ s i j : ℤ) : ℝ) * S j = 0
  push_cast
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_assoc,
    ← mul_sum]
  linarith

end MarginSquare
