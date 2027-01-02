module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Review.SymmQuadraticLimitsProof.Main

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
    (hA : Upper L A) : n ≤ (A.rank + L.card).choose L.card :=
  SymmQuadratic.letter_bound L h0 A hA.1 hA.2

/-- Proposition 5.1. The field `F` is any field over which `K` is an algebra, for instance the prime
field. The forms are defined on `W = span_F L`, of dimension `s`. -/
theorem cover (F : Type) [Field F] [Algebra F K] (L : Finset K) (d : ℕ)
    (f : Fin d → Submodule.span F (L : Set K) →ₗ[F] F)
    (hf : ∀ l, ∀ hl : l ∈ L, ∃ b, f b ⟨l, Submodule.subset_span hl⟩ = 1) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : Upper L A) :
    n ≤ (finrank F (Submodule.span F (L : Set K)) * A.rank + d).choose d :=
  SymmQuadratic.cover L d f hf A hA.1 hA.2

/-- The consequence for `s = |L| - 1`. -/
theorem cover_two (F : Type) [Field F] [Algebra F K] (L : Finset K) (h0 : (0:K) ∉ L)
    (hs : finrank F (Submodule.span F (L : Set K)) + 1 = L.card) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : Upper L A) :
    n ≤ (finrank F (Submodule.span F (L : Set K)) * A.rank + 2).choose 2 :=
  SymmQuadratic.cover_two L h0 hs A hA.1 hA.2

/-- With a primitive relation the order is quadratic in this case. -/
theorem order_two (F : Type) [Field F] [Algebra F K] (L : Finset K) (h0 : (0:K) ∉ L)
    (hs : finrank F (Submodule.span F (L : Set K)) + 1 = L.card) (hL : Primitive L) :
    QuadraticOrder L :=
  SymmQuadratic.order L hL (finrank F (Submodule.span F (L : Set K)))
    fun _ A h1 h2 _ => SymmQuadratic.cover_two L h0 hs A h1 fun i j h => h2 i j h.ne

/-- The opening triple: its only primitive relation has the coefficients `-1, -2, 4`. -/
theorem triple_relation (z₁ z₂ z₃ : ℤ) :
    (z₁ + z₂ + z₃ = 1 ∧ (z₁:ℝ) * 1 + z₂ * Real.sqrt 2 + z₃ * third = 0) ↔
      z₁ = -1 ∧ z₂ = -2 ∧ z₃ = 4 :=
  SymmQuadratic.triple_relation z₁ z₂ z₃

/-- For the opening triple and either reflection, `n ≤ binom (r + 2) 2`. -/
theorem triple_bound {n : ℕ} (skew : Bool) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Upper {1, Real.sqrt 2, third} A) (hs : Reflected skew A) :
    n ≤ (A.rank + 2).choose 2 :=
  SymmQuadratic.triple_bound skew A hA.1
    (fun i j h => by have := hA.2 i j h; simp only [mem_insert, mem_singleton] at this; exact this) hs

/-- The answer `Θ(r²)` to the opening question. -/
theorem triple_order : QuadraticOrder ({1, Real.sqrt 2, third} : Finset ℝ) :=
  SymmQuadratic.triple_order

/-- Section 5.2: `{1,2}` has a primitive relation over the rationals and `{1,3}` has none. -/
theorem small_examples : Primitive ({1, 2} : Finset ℚ) ∧ ¬ Primitive ({1, 3} : Finset ℚ) :=
  SymmQuadratic.small_examples

/-- Over the field of five elements the symbols `1, 3` have a primitive relation. -/
theorem mod_five [Fact (Nat.Prime 5)] : Primitive ({1, 3} : Finset (ZMod 5)) :=
  SymmQuadratic.mod_five

/-- Section 5.3, the display, multiplied out: for `L = {w, w+1}` and order `2m`, the rank is at least
`m w² / (w² + m - 1)`. -/
theorem joint (w : ℕ) (hw : 1 ≤ w) (m : ℕ) (skew : Bool)
    (A : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (hA : Upper {(w:ℝ), (w:ℝ)+1} A)
    (hs : Reflected skew A) :
    (m:ℝ) * w^2 ≤ A.rank * (w^2 + m - 1) :=
  SymmQuadratic.joint w hw m skew A hA.1
    (fun i j h => by simpa using hA.2 i j h) hs

/-- Section 5.3: a bound `C √n` for the rank at all orders, for `L = {w, w+1}` and either reflection,
needs `C ≥ w / (2√2)`. -/
theorem coefficient (w : ℕ) (hw : 1 ≤ w) (skew : Bool) (C : ℝ)
    (h : ∀ n : ℕ, ∃ A : Matrix (Fin n) (Fin n) ℝ, Upper {(w:ℝ), (w:ℝ)+1} A ∧ Reflected skew A ∧
      (A.rank : ℝ) ≤ C * Real.sqrt n) :
    (w:ℝ) ≤ 2 * Real.sqrt 2 * C :=
  SymmQuadratic.coefficient w hw skew C fun n => by
    obtain ⟨A, h1, h2, h3⟩ := h n
    exact ⟨A, h1.1, fun i j h => by simpa using h1.2 i j h, h2, h3⟩

end FiniteMath.Verification.SymmQuadraticLimits
