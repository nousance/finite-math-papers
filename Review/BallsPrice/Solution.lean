module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Review.BallsPriceProof.Price

@[expose] public section

/-! # The size of an imperfect rectangle

Companion to Paper 8, The largest rank balls in regular binary matrices, Lemma A.1. The square X has
every line sum d with n/3 < d < n/2. The list U consists of disjoint sets of rows A₊, A₋ and of columns
B₊, B₋ with at most d lines each. X should have zeros at equal signs and ones at opposite signs. -/

noncomputable section
namespace FiniteMath.Verification.BallsPrice
open Finset
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- Every line sum is d. -/
def Regular {n : ℕ} (X : Table n) (d : ℕ) : Prop :=
  (∀ i, #{j | X i j = true} = d) ∧ ∀ j, #{i | X i j = true} = d

/-- E: a one at equal signs or a zero at opposite signs. -/
def conflicts {n : ℕ} (X : Table n) (Ap Am Bp Bm : Finset (Fin n)) : ℕ :=
  #{c ∈ Ap ×ˢ Bp ∪ Am ×ˢ Bm | X c.1 c.2 = true} + #{c ∈ Ap ×ˢ Bm ∪ Am ×ˢ Bp | X c.1 c.2 = false}

/-- C: the zeros outside both lists. -/
def outside {n : ℕ} (X : Table n) (Ap Am Bp Bm : Finset (Fin n)) : ℕ :=
  #{c : Fin n × Fin n | c.1 ∉ Ap ∪ Am ∧ c.2 ∉ Bp ∪ Bm ∧ X c.1 c.2 = false}

/-- F(u, v) = (u + v) log (u + v) - u log u - v log v. -/
def F (u v : ℝ) : ℝ := (u + v) * Real.log (u + v) - u * Real.log u - v * Real.log v

/-- W(U) = binom(a₊ + a₋, a₊) binom(b₊ + b₋, b₋). -/
def W (ap am bp bm : ℕ) : ℕ := (ap + am).choose ap * (bp + bm).choose bm

/-- R = √(qz) with q = n - d and z = n - 2d. -/
def R (n d : ℝ) : ℝ := √((n - d) * (n - 2 * d))

/-- G of (10) for n/3 < d < n/2. -/
def G (n d : ℝ) : ℝ :=
  max (4 * (n - d - R n d / √2) * Real.log 2) (2 * F d (n - d - √(d * (n - 2 * d))))

/-- T = e^G / n. -/
def T (n d : ℝ) : ℝ := Real.exp (G n d) / n

/-- If t(U) < 8R and every class has size at least n/32, then W(U) ≤ C₁ T exp(10 E/R - C/(100 R)) with an
absolute constant C₁. -/
theorem price : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (n d : ℕ) (X : Table n), Regular X d →
    (n : ℝ) / 3 < d → (d : ℝ) < n / 2 → ∀ Ap Am Bp Bm : Finset (Fin n),
    Disjoint Ap Am → Disjoint Bp Bm →
    (∀ S ∈ ({Ap, Am, Bp, Bm} : Set (Finset (Fin n))), (n : ℝ) / 32 ≤ #S ∧ #S ≤ d) →
    4 * (d : ℝ) - (#Ap + #Am + #Bp + #Bm) < 8 * R n d →
    (W #Ap #Am #Bp #Bm : ℝ) ≤ C₁ * T n d *
      Real.exp (10 * conflicts X Ap Am Bp Bm / R n d - outside X Ap Am Bp Bm / (100 * R n d)) := by
  refine ⟨64 * Real.exp 1 ^ 2, by positivity, fun n d X hX h1 h2 Ap Am Bp Bm hA hB l ht => ?_⟩
  exact BallsCor.price hX h1 h2 hA hB l ht

end FiniteMath.Verification.BallsPrice
