module

public import Review.ExpansionProof.SeriesAlgebra

@[expose] public section

/-!
# Ordinary and marked block series

The coefficient of `z^a` for one ordinary block contains `X^(a+1)`.
The two marked cases have the same numerical weight at a given defect,
and use respectively `a+1` and `a+2` labels.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked.Series

open Finset Polynomial
open scoped Classical

/-- The common exponential `exp(2 z X)`. -/
def E : ZSeries := expLinear (C 2 * X)

/-- The ordinary block series `(exp(2 z X) - 1 - 2 z X) / (2 z)`. -/
def ordinary : ZSeries := divTwoZ (E - unit - linear (C 2 * X))

/-- The marked factor `X(1+X)(exp(2 z X)-1)^2 / 2`. -/
def marked : ZSeries := fun n =>
  C (1/2 : ℝ) * X * (1 + X) * multiply (E - unit) (E - unit) n

theorem expLinear_scaled (p : ℝ) (n : ℕ) :
    expLinear (C p * X) n = C (p ^ n / (n.factorial : ℝ)) * X ^ n := by
  rw [expLinear_apply,mul_pow,← C_pow,← mul_assoc,← C_mul,div_eq_inv_mul]

theorem E_apply (n : ℕ) : E n = C ((2 : ℝ) ^ n / n.factorial) * X ^ n :=
  expLinear_scaled _ _

theorem ordinary_identity : multiply (linear (C 2)) ordinary = E - unit - linear (C 2 * X) := by
  apply multiply_divTwoZ
  simp [E_apply,unit,linear]

@[simp] theorem ordinary_zero : ordinary 0 = 0 := by
  simp [ordinary,divTwoZ,E_apply,unit,linear]

theorem ordinary_pos (a : ℕ) (ha : 1 ≤ a) :
    ordinary a = C ((2 : ℝ) ^ a / (a+1).factorial) * X ^ (a+1) := by
  simp only [ordinary,divTwoZ,Pi.sub_apply,E_apply,unit,linear,
    show a+1 ≠ 0 by omega,show a+1 ≠ 1 by omega,ite_false,sub_zero]
  rw [← mul_assoc,← C_mul,pow_succ]
  congr 2
  ring

/-- One active block of size `l` has precisely `2^(l-1)` orientations. -/
theorem ordinary_block {l : ℕ} (hl : 2 ≤ l) :
    ordinary (l-1) = C ((2 : ℝ) ^ (l-1) / l.factorial) * X ^ l := by
  rw [ordinary_pos _ (by omega),Nat.sub_add_cancel (by omega : 1 ≤ l)]

/-- A set of ordinary blocks. The Taylor coefficient of order `k` counts
an unordered set of exactly `k` blocks. -/
def unmarked : ZSeries := exponential ordinary ordinary_zero

/-- The formal generating series whose degree `d+1` gives the transition
polynomial for deficit `d`. -/
def transition : ZSeries := multiply marked unmarked

private theorem square :
    multiply (E - unit) (E - unit) =
      expLinear (C 4 * X) - E - (E - unit) := by
  have he : multiply E E = expLinear (C 4 * X) := by
    rw [E,expLinear_add]
    rw [← add_mul,← C_add]
    norm_num
  rw [sub_multiply,multiply_sub,he,multiply_unit,unit_multiply]

private theorem factor_identity (a : ℕ) :
    (1/2 : ℝ) * (4^(a+1) / (a+1).factorial - 2^(a+1) / (a+1).factorial -
      2^(a+1) / (a+1).factorial) = factor (a+1) := by
  rw [factor,Nat.add_sub_cancel,show (4:ℝ) = 2*2 by norm_num,mul_pow,pow_succ]
  ring

theorem marked_apply (a : ℕ) :
    marked a = C (factor a) * (X^(a+1) + X^(a+2)) := by
  rw [marked,square,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,E_apply,expLinear_scaled]
  cases a with
  | zero => norm_num [unit,factor]
  | succ a =>
    rw [← factor_identity]
    simp only [unit,Nat.succ_ne_zero,ite_false,sub_zero,C_mul,C_sub]
    ring

@[simp] theorem marked_zero : marked 0 = 0 := by norm_num [marked_apply,factor]

@[simp] theorem marked_one : marked 1 = 0 := by norm_num [marked_apply,factor]

/-- At fixed defect `a ≥ 2`, the first marking contributes one block
of length `a+1`, with one label at the middle value. -/
theorem middle_factor (a : ℕ) :
    (2 : ℝ) ^ a / (a+1).factorial * (a+1) * (2^(a-1) - 1) = factor a := by
  rw [factor,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have ha' : (a : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- At the same defect the other marking uses a distinguished pair and
a second block of length `a`, with a nontrivial ordered split. -/
theorem split_factor {a : ℕ} (ha : 2 ≤ a) :
    ((2 : ℝ) / (2 : ℕ).factorial) * (2 ^ (a-1) / a.factorial) * (2^a - 2) = factor a := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [factor,Nat.succ_sub_one,pow_succ]
  norm_num
  ring

end FiniteMath.Boundary.Expansion.Marked.Series
end
