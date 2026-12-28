module

public import Review.MarginSquareProof.Seed
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! # Joining the copies -/

noncomputable section
namespace MarginSquare
open Finset
open scoped Classical

/-- Copies of a table on the diagonal, blocks of constants, and the switches that join them. -/
def glue {t : ℕ} (B : Fin 14 → Fin 14 → ℤ) (Q : Fin t → Fin t → ℤ) (P R P' R' : Fin 14 → ℤ)
    (x y : Fin t × Fin 14) : ℤ :=
  (if x.1 = y.1 then B x.2 y.2 else 0) + Q x.1 y.1 -
    ((if x.1 = y.1 ∧ x.1.val + 1 < t then P x.2 * P' y.2 else 0) +
      (if x.1 = y.1 ∧ 0 < x.1.val then R x.2 * R' y.2 else 0) -
      (if y.1.val = x.1.val + 1 then P x.2 * R' y.2 else 0) -
      (if x.1.val = y.1.val + 1 then R x.2 * P' y.2 else 0))

lemma glue_swap {t : ℕ} (B : Fin 14 → Fin 14 → ℤ) (Q : Fin t → Fin t → ℤ) (P R P' R' : Fin 14 → ℤ)
    (x y : Fin t × Fin 14) :
    glue B Q P R P' R' x y = glue (fun a b => B b a) (fun i j => Q j i) P' R' P R y x := by
  unfold glue
  by_cases h : x.1 = y.1
  · simp only [h, eq_self_iff_true, true_and, if_true]
    split_ifs <;> first | ring | omega
  · simp only [h, Ne.symm h, false_and, if_false]
    split_ifs <;> first | ring | omega

/-- A function on the blocks, extended by zero. -/
def ext {t : ℕ} (f : Fin t → ℝ) (n : ℕ) : ℝ := if h : n < t then f ⟨n, h⟩ else 0

lemma sum_at {t : ℕ} (f : Fin t → ℝ) (n : ℕ) : ∑ j : Fin t, (if j.val = n then f j else 0) = ext f n := by
  unfold ext
  split_ifs with h
  · rw [sum_eq_single ⟨n, h⟩]
    · simp
    · intro j _ hj
      rw [if_neg]; intro e; exact hj (Fin.ext e)
    · simp
  · apply sum_eq_zero
    intro j _
    rw [if_neg]; have := j.isLt; omega

/-- The amount of a switch between block n and block n + 1. -/
def jump {t : ℕ} (P' R' : Fin 14 → ℤ) (z : Fin t × Fin 14 → ℝ) (n : ℕ) : ℝ :=
  if n + 1 < t then ext (fun j => ∑ b, (P' b : ℝ) * z (j, b)) n -
    ext (fun j => ∑ b, (R' b : ℝ) * z (j, b)) (n + 1) else 0

lemma glue_apply {t : ℕ} (B : Fin 14 → Fin 14 → ℤ) (Q : Fin t → Fin t → ℤ) (P R P' R' : Fin 14 → ℤ)
    (z : Fin t × Fin 14 → ℝ) (i : Fin t) (a : Fin 14) :
    ∑ y, (glue B Q P R P' R' (i, a) y : ℝ) * z y =
      ∑ b, (B a b : ℝ) * z (i, b) + ∑ j, (Q i j : ℝ) * ∑ b, z (j, b) -
        P a * jump P' R' z i.val + R a * (if 0 < i.val then jump P' R' z (i.val - 1) else 0) := by
  have inner : ∀ j : Fin t, ∑ b, (glue B Q P R P' R' (i, a) (j, b) : ℝ) * z (j, b) =
      (if j.val = i.val then ∑ b, (B a b : ℝ) * z (j, b) else 0) + (Q i j : ℝ) * ∑ b, z (j, b) -
      ((if j.val = i.val then (if i.val + 1 < t then P a * ∑ b, (P' b : ℝ) * z (j, b) else 0) else 0) +
       (if j.val = i.val then (if 0 < i.val then R a * ∑ b, (R' b : ℝ) * z (j, b) else 0) else 0) -
       (if j.val = i.val + 1 then P a * ∑ b, (R' b : ℝ) * z (j, b) else 0) -
       (if j.val = i.val - 1 then (if 0 < i.val then R a * ∑ b, (P' b : ℝ) * z (j, b) else 0) else 0)) := by
    intro j
    have h1 : (i = j) ↔ j.val = i.val := by rw [Fin.ext_iff]; exact eq_comm
    have h2 : (i.val = j.val + 1) ↔ (j.val = i.val - 1 ∧ 0 < i.val) := by omega
    simp only [glue, h1, h2, ite_and]
    push_cast
    simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, mul_sum]
    congr 1
    · congr 1
      split_ifs <;> simp
    · congr 1
      · congr 1
        · congr 1 <;> split_ifs <;> simp [mul_assoc]
        · split_ifs <;> simp [mul_assoc]
      · split_ifs <;> simp [mul_assoc]
  rw [Fintype.sum_prod_type]
  simp only [inner, sum_sub_distrib, sum_add_distrib]
  simp only [sum_at]
  have it := i.isLt
  unfold jump ext
  have e' : i.val - 1 < t := by omega
  rcases Nat.eq_zero_or_pos i.val with h0 | h
  · have h : ¬ 0 < i.val := by omega
    by_cases h' : i.val + 1 < t
    · simp only [it, h, h', e', dite_true, dite_false, if_true, if_false, Fin.eta]; ring
    · simp only [it, h, h', e', dite_true, dite_false, if_true, if_false, Fin.eta]; ring
  · have e : i.val - 1 + 1 = i.val := by omega
    by_cases h' : i.val + 1 < t
    · simp only [it, h, h', e, e', dite_true, if_true, Fin.eta]; ring
    · simp only [it, h, h', e, e', dite_true, dite_false, if_true, if_false, Fin.eta]; ring

/-- Weighted sums over one block of rows. -/
lemma glue_weighted {t : ℕ} (B : Fin 14 → Fin 14 → ℤ) (Q : Fin t → Fin t → ℤ) (P R P' R' : Fin 14 → ℤ)
    (z : Fin t × Fin 14 → ℝ) (i : Fin t) (w : Fin 14 → ℤ) :
    ∑ a, (w a : ℝ) * ∑ y, (glue B Q P R P' R' (i, a) y : ℝ) * z y =
      ∑ b, ((∑ a, w a * B a b : ℤ) : ℝ) * z (i, b) + ((∑ a, w a : ℤ) : ℝ) * ∑ j, (Q i j : ℝ) * ∑ b, z (j, b) -
        ((∑ a, w a * P a : ℤ) : ℝ) * jump P' R' z i.val +
        ((∑ a, w a * R a : ℤ) : ℝ) * (if 0 < i.val then jump P' R' z (i.val - 1) else 0) := by
  simp only [glue_apply, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  push_cast
  simp only [sum_mul]
  congr 1
  · congr 1
    · congr 1
      simp only [mul_sum]
      rw [sum_comm]
      simp only [mul_assoc]
    · simp only [mul_assoc]
  · simp only [mul_assoc]

end MarginSquare
