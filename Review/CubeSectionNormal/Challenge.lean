module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The normal form of a dense system of tests

The passage from a system of tests of density at least `k^(-3/2)` to a system with few controls, few
chosen shifts and one vector equation, with the bounds of Lemma B.3 on the numbers of controls and of
chosen shifts. An assignment of finitely many bits is given by the set of the bits that are one. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionNormal

open Finset Real
open scoped Classical

/-- The solutions of the tests `b j + ∑ i, a j i * x i ∈ {0,1}` with rational coefficients. -/
def solutions {k m : ℕ} (a : Fin m → Fin k → ℚ) (b : Fin m → ℚ) : Finset (Finset (Fin k)) :=
  univ.filter fun x => ∀ j, b j + ∑ i ∈ x, a j i = 0 ∨ b j + ∑ i ∈ x, a j i = 1

/-- `ρ`: the largest probability of one value of `∑ i, y i • w i` for independent uniform bits `y i`. -/
def rho {n : ℕ} {G : Type} [AddCommGroup G] (w : Fin n → G) : ℝ :=
  ((univ.sup fun x : Finset (Fin n) =>
    #(univ.filter fun y : Finset (Fin n) => ∑ i ∈ y, w i = ∑ i ∈ x, w i) : ℕ) : ℝ) / 2^n

/-- A system with `h` controls, `n` exterior bits, `r` chosen shifts and an equation between vectors of
length `s`. `F` is a set of settings `x` of the controls, on which the control-only tests pass. The
chosen shifts `u j` are affine functions of `x`. The tests on the exterior bit `e` are
`y e + f x ∈ {0,1}` with `f` in the set `shifts e`, and every such `f` is an affine function of
`u 1, …, u r`. On `F` all shifts take values in `{-1,0,1}`. The vector equation is
`c₀ + ∑ i, x i • c i + ∑ e, y e • w e = 0`. -/
structure NormalForm (s h r n : ℕ) where
  F : Finset (Finset (Fin h))
  u : Fin r → Finset (Fin h) → ℚ
  affine : ∀ j, ∃ (β : ℚ) (l : Fin h → ℚ), ∀ x, u j x = β + ∑ i ∈ x, l i
  shifts : Fin n → Set (Finset (Fin h) → ℚ)
  combination : ∀ e, ∀ f ∈ shifts e, ∃ (β : ℚ) (l : Fin r → ℚ), ∀ x, f x = β + ∑ j, l j * u j x
  values : ∀ x ∈ F, (∀ j, u j x = -1 ∨ u j x = 0 ∨ u j x = 1) ∧
    ∀ e, ∀ f ∈ shifts e, f x = -1 ∨ f x = 0 ∨ f x = 1
  c₀ : Fin s → ℚ
  c : Fin h → Fin s → ℚ
  w : Fin n → Fin s → ℚ

/-- The number of solutions `(x, y)`. -/
def NormalForm.count {s h r n : ℕ} (D : NormalForm s h r n) : ℕ :=
  ∑ x ∈ D.F, #(univ.filter fun y : Finset (Fin n) =>
    (∀ e, ∀ f ∈ D.shifts e, (if e ∈ y then 1 else 0) + f x = 0 ∨ (if e ∈ y then 1 else 0) + f x = 1) ∧
    D.c₀ + ∑ i ∈ x, D.c i + ∑ e ∈ y, D.w e = 0)

/-- Lemma B.3 with the bounds on `r` and `h`. For large `k` a system of tests on `k` variables of density
at least `k^(-3/2)` has as many solutions as a system in normal form with `h` controls, `r` chosen shifts
and a vector equation of length `s ≤ 39`, on `k + s` bits in all, where `δ ≤ (3/4)^r ρ` for the density
`δ = p 2^(-s)`, `r ≤ 4 log₂ k` and `h = O(k^(1/10) log₂ k)`. -/
theorem normal_form : ∃ (C : ℝ) (k₀ : ℕ), 0 < C ∧ ∀ k ≥ k₀, ∀ (m : ℕ) (a : Fin m → Fin k → ℚ)
    (b : Fin m → ℚ), (k:ℝ)^(-(3/2):ℝ) * 2^k ≤ #(solutions a b) →
    ∃ (s h r n : ℕ) (D : NormalForm s h r n), s ≤ 39 ∧ h + n = k + s ∧ D.count = #(solutions a b) ∧
      ((#(solutions a b) : ℝ) / 2^k) * 2^(-(s:ℝ)) ≤ (3/4)^r * rho D.w ∧
      (r:ℝ) ≤ 4 * logb 2 k ∧ (h:ℝ) ≤ C * (k:ℝ)^(1/10:ℝ) * logb 2 k := by
  sorry

end FiniteMath.Verification.CubeSectionNormal
