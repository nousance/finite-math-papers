module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # Upper bounds and limits of the square-root construction

Companion to Paper 11 on prescribed off-diagonal entries, Section 5: the two ways to count monomials,
Proposition 5.1, the opening triple, and the example on the constant. Entries below the diagonal are
arbitrary unless a transpose rule is stated. -/

noncomputable section
namespace FiniteMath.Verification.SymmQuadraticLimits
open Matrix Finset Module
open scoped Classical
variable {K : Type} [Field K]

/-- Integer coefficients, with their sum equal to one over the integers. -/
def Primitive (L : Finset K) : Prop :=
  ∃ z : K → ℤ, (∑ l ∈ L, z l) = 1 ∧ (∑ l ∈ L, z l • l) = 0

/-- Zero diagonal, and entries above the diagonal in `L`. -/
def Upper (L : Finset K) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i, A i i = 0) ∧ ∀ i j, i < j → A i j ∈ L

/-- The symmetric rule (`skew = false`) or the alternating rule. -/
def Reflected (skew : Bool) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j, A j i = if skew then -A i j else A i j

/-- `N(r) = Θ(r²)` for the largest order `N(r)` of a symmetric hollow matrix of rank at most `r` with
all off-diagonal entries in `L`. -/
def QuadraticOrder (L : Finset K) : Prop :=
  ∃ (c C : ℝ) (r₀ : ℕ), 0 < c ∧ ∀ r : ℕ, r₀ ≤ r →
    (∃ n : ℕ, c * (r:ℝ)^2 ≤ n ∧ ∃ A : Matrix (Fin n) (Fin n) K, (∀ i, A i i = 0) ∧
      (∀ i j, i ≠ j → A i j ∈ L) ∧ A.IsSymm ∧ A.rank ≤ r) ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), (∀ i, A i i = 0) → (∀ i j, i ≠ j → A i j ∈ L) →
      A.IsSymm → A.rank ≤ r → (n:ℝ) ≤ C * (r:ℝ)^2

/-- The third letter `a = (1 + 2√2)/4` of the opening example. -/
def third : ℝ := (1 + 2*Real.sqrt 2)/4

/-- Section 5.2, first display: `n ≤ binom (r + |L|) |L|` when zero is not a letter. -/
theorem letter_bound (L : Finset K) (h0 : (0:K) ∉ L) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : Upper L A) : n ≤ (A.rank + L.card).choose L.card := by
  sorry

/-- Proposition 5.1. The field `F` is any field over which `K` is an algebra, for instance the prime
field. The forms are defined on `W = span_F L`, of dimension `s`. -/
theorem cover (F : Type) [Field F] [Algebra F K] (L : Finset K) (d : ℕ)
    (f : Fin d → Submodule.span F (L : Set K) →ₗ[F] F)
    (hf : ∀ l, ∀ hl : l ∈ L, ∃ b, f b ⟨l, Submodule.subset_span hl⟩ = 1) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : Upper L A) :
    n ≤ (finrank F (Submodule.span F (L : Set K)) * A.rank + d).choose d := by
  sorry

/-- The consequence for `s = |L| - 1`. -/
theorem cover_two (F : Type) [Field F] [Algebra F K] (L : Finset K) (h0 : (0:K) ∉ L)
    (hs : finrank F (Submodule.span F (L : Set K)) + 1 = L.card) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : Upper L A) :
    n ≤ (finrank F (Submodule.span F (L : Set K)) * A.rank + 2).choose 2 := by
  sorry

/-- With a primitive relation the order is quadratic in this case. -/
theorem order_two (F : Type) [Field F] [Algebra F K] (L : Finset K) (h0 : (0:K) ∉ L)
    (hs : finrank F (Submodule.span F (L : Set K)) + 1 = L.card) (hL : Primitive L) :
    QuadraticOrder L := by
  sorry

/-- The opening triple: its only primitive relation has the coefficients `-1, -2, 4`. -/
theorem triple_relation (z₁ z₂ z₃ : ℤ) :
    (z₁ + z₂ + z₃ = 1 ∧ (z₁:ℝ) * 1 + z₂ * Real.sqrt 2 + z₃ * third = 0) ↔
      z₁ = -1 ∧ z₂ = -2 ∧ z₃ = 4 := by
  sorry

/-- For the opening triple and either reflection, `n ≤ binom (r + 2) 2`. -/
theorem triple_bound {n : ℕ} (skew : Bool) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Upper {1, Real.sqrt 2, third} A) (hs : Reflected skew A) :
    n ≤ (A.rank + 2).choose 2 := by
  sorry

/-- The answer `Θ(r²)` to the opening question. -/
theorem triple_order : QuadraticOrder ({1, Real.sqrt 2, third} : Finset ℝ) := by
  sorry

/-- Section 5.2: `{1,2}` has a primitive relation over the rationals and `{1,3}` has none. -/
theorem small_examples : Primitive ({1, 2} : Finset ℚ) ∧ ¬ Primitive ({1, 3} : Finset ℚ) := by
  sorry

/-- Over the field of five elements the symbols `1, 3` have a primitive relation. -/
theorem mod_five [Fact (Nat.Prime 5)] : Primitive ({1, 3} : Finset (ZMod 5)) := by
  sorry

/-- Section 5.3, the display, multiplied out: for `L = {w, w+1}` and order `2m`, the rank is at least
`m w² / (w² + m - 1)`. -/
theorem joint (w : ℕ) (hw : 1 ≤ w) (m : ℕ) (skew : Bool)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (hA : Upper {(w:ℝ), (w:ℝ)+1} A)
    (hs : Reflected skew A) :
    (m:ℝ) * w^2 ≤ A.rank * (w^2 + m - 1) := by
  sorry

/-- Section 5.3: a bound `C √n` for the rank at all orders, for `L = {w, w+1}` and either reflection,
needs `C ≥ w / (2√2)`. -/
theorem coefficient (w : ℕ) (hw : 1 ≤ w) (skew : Bool) (C : ℝ)
    (h : ∀ n : ℕ, ∃ A : Matrix (Fin n) (Fin n) ℝ, Upper {(w:ℝ), (w:ℝ)+1} A ∧ Reflected skew A ∧
      (A.rank : ℝ) ≤ C * Real.sqrt n) :
    (w:ℝ) ≤ 2 * Real.sqrt 2 * C := by
  sorry

end FiniteMath.Verification.SymmQuadraticLimits
