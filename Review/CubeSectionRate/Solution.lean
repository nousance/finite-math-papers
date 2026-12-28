module

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Review.CubeSectionRateProof.RateSizes
public import Review.CubeSectionRateProof.CoefCost

@[expose] public section

/-! # How sparse are the sizes of cube sections?

The number of sizes of density at least `M k^(-3/2)` of sections of the binary cube by linear planes of
dimension `k`, and the lemmas of the proof. The proof uses the inverse Littlewood-Offord theorem of
Nguyen and Vu, which is not in Mathlib. It is stated below as `InverseLittlewoodOfford` and is a
hypothesis of the results that use it. An assignment of finitely many bits is given by the set of the
bits that are one. -/

noncomputable section
namespace FiniteMath.Verification.CubeSectionRate

open Finset Filter Real Module
open scoped Classical

/-- `S_k`: the numbers of points with all coordinates `0` or `1` on the linear planes of dimension `k`
in every ambient dimension. -/
def linearSizes (k : ℕ) : Set ℕ :=
  {q | ∃ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)),
    finrank ℝ V = k ∧ q = {x : Fin n → ℝ | x ∈ V ∧ ∀ i, x i = 0 ∨ x i = 1}.ncard}

/-- The largest number of sign patterns `η` with the same signed sum `∑ ± v i`. -/
def signHits {n : ℕ} {G : Type} [AddCommGroup G] (v : Fin n → G) : ℕ :=
  univ.sup fun η : Fin n → Bool => #(univ.filter fun η' : Fin n → Bool =>
    ∑ i, (if η' i then v i else - v i) = ∑ i, (if η i then v i else - v i))

/-- H. Nguyen and V. Vu, Optimal inverse Littlewood-Offord theorems, Theorems 2.1 and 2.4, for signs
`±1`. Let `A > 0` and `0 < ε < 1`. For large `n`, if some value of a signed sum of `v 1, …, v n` in a
torsion-free abelian group has probability `ρ ≥ n^(-A)`, then all but `ε n` of the `v i` lie in a proper
symmetric generalized arithmetic progression of bounded rank `r` and size `O(ρ⁻¹ n^(-r/2))`. -/
def InverseLittlewoodOfford : Prop :=
  ∀ A ε : ℝ, 0 < A → 0 < ε → ε < 1 → ∃ (R n₀ : ℕ) (C : ℝ), ∀ n ≥ n₀,
    ∀ (G : Type) [AddCommGroup G] [IsAddTorsionFree G] (v : Fin n → G),
      (n:ℝ)^(-A) ≤ (signHits v : ℝ) / 2^n →
      ∃ r ≤ R, ∃ (N : Fin r → ℕ) (γ : Fin r → G),
        Set.InjOn (fun c : Fin r → ℤ => ∑ l, c l • γ l) {c | ∀ l, |c l| ≤ N l} ∧
        (#(univ.filter fun i => ¬ ∃ c : Fin r → ℤ, (∀ l, |c l| ≤ N l) ∧ v i = ∑ l, c l • γ l) : ℝ)
          ≤ ε * n ∧
        (∏ l, (2 * (N l : ℝ) + 1)) ≤ C * ((signHits v : ℝ) / 2^n)⁻¹ * (n:ℝ)^(-(r:ℝ)/2)

/-- The solutions of the tests `b j + ∑ i, a j i * x i ∈ {0,1}` with rational coefficients. -/
def solutions {k m : ℕ} (a : Fin m → Fin k → ℚ) (b : Fin m → ℚ) : Finset (Finset (Fin k)) :=
  univ.filter fun x => ∀ j, b j + ∑ i ∈ x, a j i = 0 ∨ b j + ∑ i ∈ x, a j i = 1

/-- `ρ`: the largest probability of one value of `∑ i, y i • w i` for independent uniform bits `y i`. -/
def rho {n : ℕ} {G : Type} [AddCommGroup G] (w : Fin n → G) : ℝ :=
  ((univ.sup fun x : Finset (Fin n) =>
    #(univ.filter fun y : Finset (Fin n) => ∑ i ∈ y, w i = ∑ i ∈ x, w i) : ℕ) : ℝ) / 2^n

/-- Theorem B.1, first assertion: the sizes at least `M k^(-3/2) 2^k` number at most
`2^(k - k^(9/10))` for all large `k`. -/
theorem rate (H : InverseLittlewoodOfford) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ k : ℕ in atTop,
    (({q ∈ linearSizes k | M * (k:ℝ)^(-(3/2):ℝ) * 2^k ≤ (q:ℝ)}).ncard : ℝ) ≤
      (2:ℝ)^((k:ℝ) - (k:ℝ)^(9/10:ℝ)) := by
  obtain ⟨M, hM, h⟩ := CubeRate.rate_proof H
  exact ⟨M, hM, h⟩

#print axioms rate

/-- Theorem B.1, second assertion: `|S_k| = O(2^k k^(-3/2))`. -/
theorem density (H : InverseLittlewoodOfford) :
    (fun k : ℕ => ((linearSizes k).ncard : ℝ)) =O[atTop]
      fun k : ℕ => (2:ℝ)^k * (k:ℝ)^(-(3/2):ℝ) := by
  exact CubeRate.density_proof H

#print axioms density

/-- Lemma B.2: at density at least `k^(-3/2)` one can choose at most 39 forms so that each form, after
subtraction of a combination of the chosen forms, has `O(k^(1/10))` nonzero variable coefficients. -/
theorem few_sums : ∃ (C : ℝ) (k₀ : ℕ), 0 < C ∧ ∀ k ≥ k₀, ∀ (m : ℕ) (a : Fin m → Fin k → ℚ)
    (b : Fin m → ℚ), (k:ℝ)^(-(3/2):ℝ) * 2^k ≤ #(solutions a b) →
    ∃ T : Finset (Fin m), #T ≤ 39 ∧ ∀ j, ∃ c : Fin m → ℚ,
      (#(univ.filter fun i => a j i ≠ ∑ t ∈ T, c t * a t i) : ℝ) ≤ C * (k:ℝ)^(1/10:ℝ) := by
  obtain ⟨C, k₀, hC, h⟩ := CubeRate.few_forms
  refine ⟨C, k₀, hC, fun k hk m a b hp => ?_⟩
  have h1 := h (Fin k) (Fin m) (by simpa using hk) a b
  rw [Fintype.card_fin] at h1
  refine h1 (hp.trans (le_of_eq ?_))
  congr 2
  ext x
  simp [solutions, CubeRate.sols]

#print axioms few_sums

/-- Lemma B.3, the product bound. There are `h₀` old controls `x`, `r` bits `z` with the tests
`z j + f j x ∈ {0,1}`, where the linear parts of the affine forms `f j` are independent, and `n` further
bits `y` with a vector equation `∑ e, y e • w e = c x z`. The proportion of the assignments that pass
these tests and the equation is at most `(3/4)^r ρ`. -/
theorem pay_twice {h₀ r n : ℕ} {G : Type} [AddCommGroup G] (β : Fin r → ℚ)
    (l : Fin r → Fin h₀ → ℚ) (hl : LinearIndependent ℚ l) (w : Fin n → G)
    (c : Finset (Fin h₀) → Finset (Fin r) → G) :
    ((∑ x : Finset (Fin h₀), ∑ z : Finset (Fin r), if (∀ j,
        (if j ∈ z then 1 else 0) + (β j + ∑ i ∈ x, l j i) = 0 ∨
        (if j ∈ z then 1 else 0) + (β j + ∑ i ∈ x, l j i) = 1) then
        #(univ.filter fun y : Finset (Fin n) => ∑ e ∈ y, w e = c x z) else 0 : ℕ) : ℝ) / 2^(h₀+r+n) ≤
      (3/4)^r * rho w := by
  exact CubeRate.pay_twice_proof β l hl w c

#print axioms pay_twice

/-- Lemma B.4. Let `w 1, …, w d` be distinct and `ρ ≥ 1/P`, where `P ≤ 2^39 k^(3/2)`. Then
`d ≤ k^(1/4) + O(P^(2/3))`. In some order the `w j` are integer combinations of `g = O(k^(1/4))`
generators, with coordinates of absolute value at most `k^2`, and the matrix of the coordinates is one
of at most `2^(O(P^(2/3) + (log₂ k)^2))` matrices that depend only on `k`, `P` and `d`. -/
theorem coefficient_cost (H : InverseLittlewoodOfford) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    ∀ P : ℝ, 1 ≤ P → P ≤ 2^39 * (k:ℝ)^(3/2:ℝ) → ∀ d : ℕ, d ≤ 2 * k →
      ∃ (g : ℕ) (𝒜 : Finset (Fin d → Fin g → ℤ)), (g:ℝ) ≤ C * (k:ℝ)^(1/4:ℝ) ∧
        logb 2 #𝒜 ≤ C * (P^(2/3:ℝ) + (logb 2 k)^2) ∧
        (∀ A ∈ 𝒜, ∀ j l, |A j l| ≤ k^2) ∧
        ∀ (G : Type) [AddCommGroup G] [IsAddTorsionFree G] (w : Fin d → G), Function.Injective w →
          1/P ≤ rho w →
          (d:ℝ) ≤ (k:ℝ)^(1/4:ℝ) + C * P^(2/3:ℝ) ∧
          ∃ A ∈ 𝒜, ∃ (σ : Equiv.Perm (Fin d)) (γ : Fin g → G), ∀ j, w (σ j) = ∑ l, A j l • γ l := by
  exact CubeRate.coefficient_cost_proof H

#print axioms coefficient_cost

end FiniteMath.Verification.CubeSectionRate
