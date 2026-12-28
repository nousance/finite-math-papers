module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Review.CubeSectionRateProof.Normal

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

/-- Affine functions in the form of the proof modules. -/
theorem affine_of_mem {h : ℕ} {f : CubeRate.Fn h} (hf : f ∈ CubeRate.W1 h) :
    ∃ (β : ℚ) (l : Fin h → ℚ), ∀ x, f x = β + ∑ i ∈ x, l i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hf
  refine ⟨c none, fun i => c (some i), fun x => ?_⟩
  rw [← hc, Finset.sum_apply, Fintype.sum_option]
  simp

theorem combination_of_mem {h r : ℕ} {u : Fin r → CubeRate.Fn h} {f : CubeRate.Fn h}
    (hf : f ∈ Submodule.span ℚ (insert 1 (Set.range u))) :
    ∃ (β : ℚ) (l : Fin r → ℚ), ∀ x, f x = β + ∑ j, l j * u j x := by
  obtain ⟨β, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hf
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hz
  refine ⟨β, l, fun x => ?_⟩
  rw [← hl]; simp

/-- The normal form of the proof modules. -/
def ofCore {s h r n : ℕ} (D : CubeRate.Core s h r n) : NormalForm s h r n where
  F := D.F
  u := D.u
  affine j := affine_of_mem (D.hu j)
  shifts := D.Sh
  combination e f hf := combination_of_mem (D.hSh e f hf)
  values x hx := ⟨fun j => by have := D.hu1 j x hx; tauto, fun e f hf => by have := D.hSh1 e f hf x hx; tauto⟩
  c₀ := D.c₀
  c := D.c
  w := D.w

theorem ofCore_count {s h r n : ℕ} (D : CubeRate.Core s h r n) : (ofCore D).count = D.count := by
  unfold NormalForm.count CubeRate.Core.count CubeRate.Core.fibre
  refine sum_congr rfl fun x hx => congrArg card (Finset.ext fun y => ?_)
  simp only [mem_filter, mem_univ, true_and]
  refine and_congr_left fun _ => forall_congr' fun e => forall₂_congr fun f hf => ?_
  rcases D.hSh1 e f hf x hx with h | h | h <;> by_cases he : e ∈ y <;> simp [h, he] <;> norm_num

/-- Lemma B.3 with the bounds on `r` and `h`. For large `k` a system of tests on `k` variables of density
at least `k^(-3/2)` has as many solutions as a system in normal form with `h` controls, `r` chosen shifts
and a vector equation of length `s ≤ 39`, on `k + s` bits in all, where `δ ≤ (3/4)^r ρ` for the density
`δ = p 2^(-s)`, `r ≤ 4 log₂ k` and `h = O(k^(1/10) log₂ k)`. -/
theorem normal_form : ∃ (C : ℝ) (k₀ : ℕ), 0 < C ∧ ∀ k ≥ k₀, ∀ (m : ℕ) (a : Fin m → Fin k → ℚ)
    (b : Fin m → ℚ), (k:ℝ)^(-(3/2):ℝ) * 2^k ≤ #(solutions a b) →
    ∃ (s h r n : ℕ) (D : NormalForm s h r n), s ≤ 39 ∧ h + n = k + s ∧ D.count = #(solutions a b) ∧
      ((#(solutions a b) : ℝ) / 2^k) * 2^(-(s:ℝ)) ≤ (3/4)^r * rho D.w ∧
      (r:ℝ) ≤ 4 * logb 2 k ∧ (h:ℝ) ≤ C * (k:ℝ)^(1/10:ℝ) * logb 2 k := by
  obtain ⟨C, k₀, hC, H⟩ := CubeRate.normal_form
  refine ⟨C, k₀, hC, fun k hk m a b hp => ?_⟩
  have hs : CubeRate.sols a b = solutions a b := by ext x; simp [CubeRate.sols, solutions]
  obtain ⟨s, h, r, n, D, h1, h2, h3, h4, h5, h6⟩ := H (Fin k) (Fin m) (by simpa using hk) a b
    (by rw [Fintype.card_fin, hs]; exact hp)
  rw [Fintype.card_fin] at h2 h3 h4
  rw [hs] at h5
  refine ⟨s, h, r, n, ofCore D, h1, h2, (ofCore_count D).trans h5, ?_, h4, h3⟩
  rw [h5] at h6
  have h7 : (#(solutions a b) : ℝ) * 4^r ≤ 3^r * 2^h * (CubeRate.maxHits D.w : ℝ) := by exact_mod_cast h6
  have h8 : rho (ofCore D).w = (CubeRate.maxHits D.w : ℝ) / 2^n := by
    unfold rho CubeRate.maxHits; congr!
  have h9 : (2:ℝ)^h * 2^n = 2^k * 2^s := by rw [← pow_add, ← pow_add, h2]
  rw [h8, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_pow, ← div_eq_mul_inv, div_div, ← h9,
    div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (#(solutions a b) : ℝ) * (4^r * 2^n) = (#(solutions a b) * 4^r) * 2^n := by ring
    _ ≤ (3^r * 2^h * (CubeRate.maxHits D.w : ℝ)) * 2^n := by gcongr
    _ = _ := by ring

#print axioms normal_form

end FiniteMath.Verification.CubeSectionNormal
