module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Finite weighted sampling in Section 12.3 of Kernels of random weighted graphs.
A description i gives outcome x weight w i x, of which a i x is accepted.
For exact loss the accepted outcomes are disjoint across descriptions.
The target u can count either the accepted outcomes or their larger union.
Only the pointwise sandwich and the individual mass bounds are needed.
-/

namespace KernelEvent

open Finset

noncomputable section

variable {I X : Type*} [Fintype I] [Fintype X]

def combined (w : I → X → ℝ) (x : X) : ℝ := ∑ i, w i x

def mass (v : X → ℝ) : ℝ := ∑ x, v x

def test (v f : X → ℝ) : ℝ := ∑ x, v x * f x

theorem mass_combined (w : I → X → ℝ) :
    mass (combined w) = ∑ i, mass (w i) :=
  sum_comm

/-- No positivity is needed for this summation. Individual descriptions may be empty. -/
theorem bounds (w a : I → X → ℝ) (u : X → ℝ) (ε : ℝ)
    (h : ∀ i, (1 - ε) * mass (w i) ≤ mass (a i))
    (lo : ∀ x, combined a x ≤ u x)
    (hi : ∀ x, u x ≤ combined w x) :
    (1 - ε) * mass (combined w) ≤ mass u ∧ mass u ≤ mass (combined w) := by
  constructor
  · calc
      _ = ∑ i, (1 - ε) * mass (w i) := by rw [mass_combined, mul_sum]
      _ ≤ ∑ i, mass (a i) := sum_le_sum fun i _ => h i
      _ = mass (combined a) := (mass_combined a).symm
      _ ≤ mass u := sum_le_sum fun x _ => lo x
  · exact sum_le_sum fun x _ => hi x

theorem test_bounds (u v f : X → ℝ) (pos : ∀ x, 0 ≤ u x)
    (hi : ∀ x, u x ≤ v x) (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) :
    0 ≤ test u f ∧ test u f ≤ mass u ∧ test u f ≤ test v f ∧
    test v f - test u f ≤ mass v - mass u := by
  refine ⟨sum_nonneg (fun x _ => mul_nonneg (pos x) (f0 x)), ?_, ?_, ?_⟩
  · exact sum_le_sum fun x _ => mul_le_of_le_one_right (pos x) (f1 x)
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hi x) (f0 x)
  · unfold test mass
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    rw [← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (hi x)) (f1 x)

/-- For every [0,1]-valued test, including every event indicator,
the relative loss of mass controls the change after normalisation. -/
theorem compare (v u f : X → ℝ) (pos : ∀ x, 0 ≤ u x)
    (hi : ∀ x, u x ≤ v x) (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1)
    (hu : 0 < mass u) (hv : 0 < mass v) :
    |test v f / mass v - test u f / mass u| ≤ (mass v - mass u) / mass v := by
  obtain ⟨h0, h1, h2, h3⟩ := test_bounds u v f pos hi f0 f1
  have le : mass u ≤ mass v := sum_le_sum fun x _ => hi x
  rw [div_sub_div _ _ hv.ne' hu.ne']
  have prod : 0 < mass v * mass u := mul_pos hv hu
  rw [abs_div, abs_of_pos prod, div_le_div_iff₀ prod hv]
  rw [mul_comm (mass v) (mass u), ← mul_assoc]
  apply (mul_le_mul_iff_left₀ hv).mpr
  rw [abs_le]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right h2 hu.le,
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr le)]
  · nlinarith only [mul_le_mul_of_nonneg_right h3 hu.le,
      mul_nonneg h0 (sub_nonneg.mpr le)]

theorem sample (w a : I → X → ℝ) (u f : X → ℝ) (ε : ℝ) (hε : ε < 1)
    (h : ∀ i, (1 - ε) * mass (w i) ≤ mass (a i))
    (lo : ∀ x, combined a x ≤ u x)
    (hi : ∀ x, u x ≤ combined w x)
    (pos : ∀ x, 0 ≤ u x) (hw : 0 < mass (combined w))
    (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) :
    0 < mass u ∧ |test (combined w) f / mass (combined w) - test u f / mass u| ≤ ε := by
  have hmin := (bounds w a u ε h lo hi).1
  have hu := lt_of_lt_of_le (mul_pos (sub_pos.mpr hε) hw) hmin
  refine ⟨hu, (compare _ _ _ pos hi f0 f1 hu hw).trans ?_⟩
  rw [div_le_iff₀ hw]
  linarith

end

end KernelEvent
