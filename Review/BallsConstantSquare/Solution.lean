module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Review.BallsConstantSquareProof.Moment

@[expose] public section

/-! # Constant squares in a random table

Companion to Paper 8, Rank distance in regular binary matrices, the probabilistic half of the
theorem on counting a ball exactly. A table has m rows and n columns, prescribed row sums r and
column sums c, and is chosen uniformly. Let k be the least positive integer for which no k by k
submatrix is constant. The rows and columns of a submatrix need not be consecutive. -/

noncomputable section
namespace FiniteMath.Verification.BallsConstantSquare
open Finset
open scoped Classical

abbrev Table (m n : ℕ) := Fin m → Fin n → Bool

/-- The tables with row sums r and column sums c. -/
def tables {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) : Finset (Table m n) :=
  univ.filter fun X => (∀ i, #{j | X i j = true} = r i) ∧ ∀ j, #{i | X i j = true} = c j

/-- X has a constant submatrix with u rows and u columns. -/
def Constant {m n : ℕ} (u : ℕ) (X : Table m n) : Prop :=
  ∃ (I : Finset (Fin m)) (J : Finset (Fin n)) (b : Bool), #I = u ∧ #J = u ∧ ∀ i ∈ I, ∀ j ∈ J, X i j = b

/-- The least positive k for which no k by k submatrix is constant. -/
def least {m n : ℕ} (X : Table m n) : ℕ := sInf {k | 1 ≤ k ∧ ¬ Constant k X}

/-- The probability of an event for a uniform table with the given margins. -/
def pr {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (E : Table m n → Prop) : ℝ :=
  (#{X ∈ tables r c | E X} : ℝ) / #(tables r c)

/-- The mean of F for a uniform table with the given margins. -/
def mean {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (F : Table m n → ℝ) : ℝ := (∑ X ∈ tables r c, F X) / #(tables r c)

/-- The number k exists. -/
theorem least_spec {m n : ℕ} (X : Table m n) : 1 ≤ least X ∧ ¬ Constant (least X) X := BallsSq.least_spec X

/-- The displayed bound: if the row sums differ by at most Delta and every column sum is between
eta m and (1 - eta) m, then pr(k > u) ≤ 2 binom(m, u) binom(n, u) 2^(u Delta - eta u^2). -/
theorem constant_square {m n : ℕ} {r : Fin m → ℕ} {c : Fin n → ℕ} {Δ : ℕ} (hΔ : ∀ i j, r i ≤ r j + Δ) {η : ℝ} (hη : 0 ≤ η)
    (hc : ∀ j, η * m ≤ c j ∧ (c j : ℝ) ≤ (1 - η) * m) (hT : (tables r c).Nonempty) (u : ℕ) :
    pr r c (fun X => u < least X) ≤ 2 * m.choose u * n.choose u * 2 ^ ((u : ℝ) * Δ - η * u ^ 2) := BallsSq.square hΔ hη (fun j => (hc j).1) (fun j => (hc j).2) hT u

/-- Let N = m + n. If the row sums differ by at most C log N and every column sum is between eta m
and (1 - eta) m, then the mean of N^(a k) is at most exp(K log^2 N), with K depending on eta, C, a. -/
theorem moment {η : ℝ} (hη : 0 < η) (C a : ℝ) : ∃ K : ℝ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ (r : Fin m → ℕ) (c : Fin n → ℕ),
    (tables r c).Nonempty → (∀ i j, (r i : ℝ) ≤ r j + C * Real.log (m + n)) →
      (∀ j, η * m ≤ c j ∧ (c j : ℝ) ≤ (1 - η) * m) →
        mean r c (fun X => ((m : ℝ) + n) ^ (a * least X)) ≤ Real.exp (K * Real.log (m + n) ^ 2) := BallsSq.moment hη C a

/-- The same with rows and columns exchanged. -/
theorem moment_columns {η : ℝ} (hη : 0 < η) (C a : ℝ) : ∃ K : ℝ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ (r : Fin m → ℕ) (c : Fin n → ℕ),
    (tables r c).Nonempty → (∀ i j, (c i : ℝ) ≤ c j + C * Real.log (m + n)) →
      (∀ i, η * n ≤ r i ∧ (r i : ℝ) ≤ (1 - η) * n) →
        mean r c (fun X => ((m : ℝ) + n) ^ (a * least X)) ≤ Real.exp (K * Real.log (m + n) ^ 2) := BallsSq.moment_columns hη C a

end FiniteMath.Verification.BallsConstantSquare
