module

public import FiniteMath.ExactWalk.Base

@[expose] public section

/-!
# Trace loss from two independent sign patterns

Multiplying the two coordinate signs gives the diagonal mask. In the
average of the trace, the mask product on coordinates i and j contributes
the square of the corresponding sign correlation.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {J : Type} [Fintype J] {P : Matrix J J ℝ}

private theorem mask_sign_product (a b : Bit) :
    -(sign (a + b) : ℝ) = (sign a : ℝ) * (sign b : ℝ) := by
  have h : ∀ x y : Bit, -sign (x + y) = sign x * sign y := by decide
  exact_mod_cast h a b

/-- A coordinate's correlation with itself is one for a normalized law. -/
theorem corr_self (μ : (J → Bit) → ℝ) (hμ : (∑ x, μ x) = 1) (i : J) :
    corr μ i i = 1 := by
  have h (x : J → Bit) : vec x i * vec x i = 1 := by
    have ht : ∀ a : Bit, sign a * sign a = 1 := by decide
    unfold vec
    exact_mod_cast ht (x i)
  simpa only [corr, h, mul_one] using hμ

/-- Expand the loss before averaging. Symmetry turns the product of
transposed entries into a square. -/
theorem mask_trace_loss (hs : Pᵀ = P) (hi : P * P = P) (x y : J → Bit) :
    Matrix.trace P - Matrix.trace (P * mask (x+y) * P * mask (x+y)) =
      ∑ i, ∑ j, (P i j)^2 * (1 - (vec x i * vec x j) * (vec y i * vec y j)) := by
  have htr := congrArg Matrix.trace hi
  rw [← htr, Matrix.trace, Matrix.trace, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.diag_apply, mask, Matrix.mul_diagonal,
    Matrix.mul_apply, Matrix.mul_apply, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have he : P j i = P i j := congrArg (fun M => M i j) hs
  rw [Matrix.mul_diagonal, he, Pi.add_apply, Pi.add_apply,
    mask_sign_product, mask_sign_product]
  unfold vec
  ring

private theorem average_product_loss {X : Type} [Fintype X] (μ f : X → ℝ)
    (hμ : (∑ x, μ x) = 1) (a : ℝ) :
    (∑ x, ∑ y, μ x * μ y * (a * (1 - f x * f y))) =
      a * (1 - (∑ x, μ x * f x)^2) := by
  calc
    _ = a * ((∑ x, μ x) * (∑ y, μ y) - (∑ x, μ x * f x)^2) := by
      rw [sq, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    _ = _ := by rw [hμ, one_mul]

private theorem swap_double_sum {X : Type} [Fintype X] (f : X → X → J → J → ℝ) :
    (∑ x, ∑ y, ∑ i, ∑ j, f x y i j) = ∑ i, ∑ j, ∑ x, ∑ y, f x y i j := by
  calc
    _ = ∑ x, ∑ i, ∑ j, ∑ y, f x y i j := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

/-- The mean loss is a weighted sum of squared matrix entries. Each weight
is the deficit of a squared pair correlation from one. -/
theorem average_mask_trace_loss (hs : Pᵀ = P) (hi : P * P = P)
    (μ : (J → Bit) → ℝ) (hμ : (∑ x, μ x) = 1) :
    (∑ x, ∑ y, μ x * μ y *
      (Matrix.trace P - Matrix.trace (P * mask (x+y) * P * mask (x+y)))) =
      ∑ i, ∑ j, (P i j)^2 * (1 - (corr μ i j)^2) := by
  simp_rw [mask_trace_loss hs hi, mul_sum]
  rw [swap_double_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    average_product_loss μ (fun x => vec x i * vec x j) hμ _

end LazyWalk.Exact
