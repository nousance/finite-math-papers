module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! # The seed of order 14 -/

noncomputable section
namespace MarginSquare
open Finset

/-- The table B of the paper. -/
def seed : Fin 14 → Fin 14 → ℤ := ![![1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
  ![1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0],
  ![1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0],
  ![0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0],
  ![0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1],
  ![0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0],
  ![0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1],
  ![0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0],
  ![0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1],
  ![0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0],
  ![0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1],
  ![1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1],
  ![1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0],
  ![1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0]]

/-- Certificate: E B = 3 (1 - y e₈ᵀ). -/
def cert : Fin 14 → Fin 14 → ℤ := ![![4, 18, -4, 16, 3, -4, -2, 0, -13, 1, 3, 5, -2, -18],
  ![18, 27, 6, 21, 9, 0, 0, 0, -15, -3, -6, -6, -15, -30],
  ![-4, 6, -8, 8, 0, -5, -1, 0, -8, 5, 6, 7, 5, -6],
  ![16, 21, 8, 16, 6, 2, 1, 0, -10, -5, -6, -7, -14, -24],
  ![3, 9, 0, 6, 3, 0, 0, 0, -6, 0, 0, 0, -3, -9],
  ![-4, 0, -5, 2, 0, -2, -1, 0, -2, 2, 3, 4, 5, 0],
  ![-2, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, 2, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-13, -15, -8, -10, -6, -2, -1, 0, 7, 5, 6, 7, 11, 18],
  ![1, -3, 5, -5, 0, 2, 1, 0, 5, -2, -3, -4, -2, 3],
  ![3, -6, 6, -6, 0, 3, 0, 0, 6, -3, -3, -6, -3, 6],
  ![5, -6, 7, -7, 0, 4, 2, 0, 7, -4, -6, -8, -4, 6],
  ![-2, -15, 5, -14, -3, 5, 1, 0, 11, -2, -3, -4, 1, 15],
  ![-18, -30, -6, -24, -9, 0, 0, 0, 18, 3, 6, 6, 15, 33]]

/-- The null vector (-13, -11, ..., 13). -/
def null (a : Fin 14) : ℤ := 2 * (a : ℕ) - 13

/-- Rows 1, 2 and rows 8, 13; columns 1, 12 and columns 6, 10. -/
def rowOut (a : Fin 14) : ℤ := if a = 0 ∨ a = 1 then 1 else 0
def rowIn (a : Fin 14) : ℤ := if a = 7 ∨ a = 12 then 1 else 0
def colOut (a : Fin 14) : ℤ := if a = 0 ∨ a = 11 then 1 else 0
def colIn (a : Fin 14) : ℤ := if a = 5 ∨ a = 9 then 1 else 0

lemma seed_row : ∀ a, ∑ b, seed a b = 6 := by decide +kernel
lemma seed_col : ∀ b, ∑ a, seed a b = 6 := by decide +kernel
lemma seed_null : ∀ a, ∑ b, seed a b * null b = 0 := by decide +kernel
lemma null_seed : ∀ b, ∑ a, null a * seed a b = 0 := by decide +kernel
lemma cert_seed : ∀ a c, ∑ b, cert a b * seed b c = 3 * ((if a = c then 1 else 0) - if c = 7 then null a else 0) := by
  decide +kernel
lemma null_sum : ∑ a, null a = 0 := by decide +kernel
lemma null_rowOut : ∑ a, null a * rowOut a = -24 := by decide +kernel
lemma null_rowIn : ∑ a, null a * rowIn a = 12 := by decide +kernel
lemma null_colOut : ∑ a, null a * colOut a = -4 := by decide +kernel
lemma null_colIn : ∑ a, null a * colIn a = 2 := by decide +kernel
lemma sum_rowOut : ∑ a, rowOut a = 2 := by decide +kernel
lemma sum_rowIn : ∑ a, rowIn a = 2 := by decide +kernel
lemma sum_colOut : ∑ a, colOut a = 2 := by decide +kernel
lemma sum_colIn : ∑ a, colIn a = 2 := by decide +kernel

/-- The diagonal blocks stay binary. -/
lemma seed_bits : ∀ a b, ∀ e f : Fin 2, seed a b - ((e : ℕ) * (rowOut a * colOut b) + (f : ℕ) * (rowIn a * colIn b)) = 0 ∨
    seed a b - ((e : ℕ) * (rowOut a * colOut b) + (f : ℕ) * (rowIn a * colIn b)) = 1 := by decide +kernel
lemma cross_bits : ∀ a b, (rowOut a * colIn b = 0 ∨ rowOut a * colIn b = 1) ∧
    (rowIn a * colOut b = 0 ∨ rowIn a * colOut b = 1) := by decide +kernel

/-- The kernel of the seed is spanned by the null vector. -/
lemma seed_kernel (z : Fin 14 → ℝ) (h : ∀ a, ∑ b, (seed a b : ℝ) * z b = 0) (a : Fin 14) :
    z a = z 7 * null a := by
  have e : ∑ b, (cert a b : ℝ) * ∑ c, (seed b c : ℝ) * z c = 0 := by simp [h]
  have e2 : ∑ b, (cert a b : ℝ) * ∑ c, (seed b c : ℝ) * z c =
      ∑ c, (∑ b, (cert a b : ℝ) * seed b c) * z c := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    simp only [mul_assoc]
  have e3 : ∀ c, ∑ b, (cert a b : ℝ) * seed b c =
      3 * ((if a = c then 1 else 0) - if c = 7 then (null a : ℝ) else 0) := by
    intro c
    have := congrArg (Int.cast : ℤ → ℝ) (cert_seed a c)
    push_cast at this
    exact this
  rw [e2] at e
  simp only [e3, mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq, sum_ite_eq', mem_univ, if_true] at e
  linarith

end MarginSquare
