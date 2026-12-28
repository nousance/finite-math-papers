module

public import Review.MarginHalfProof.Rate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # Half density

Paper 8, Section 9. Both dimensions are even, every row has n/2 ones and every column of a table
with u rows has u/2 ones. Here b = binom(n, n/2). -/

noncomputable section
namespace FiniteMath.Verification.MarginHalf
open Finset Matrix
open scoped Classical

/-- All row sums are a and all column sums are c. -/
def Regular {m n : ℕ} (a c : ℕ) (Y : Fin m → Fin n → Bool) : Prop :=
  (∀ i, #{j | Y i j = true} = a) ∧ ∀ j, #{i | Y i j = true} = c

/-- The deficiency m - rk Y, with the rank over the reals. -/
def deficiency {m n : ℕ} (Y : Fin m → Fin n → Bool) : ℕ :=
  m - (Matrix.of fun i j => if Y i j then (1 : ℝ) else 0).rank

/-- The probability of an event for a uniform regular table. -/
def pr (m n a c : ℕ) (E : (Fin m → Fin n → Bool) → Prop) : ℝ :=
  (#{Y : Fin m → Fin n → Bool | Regular a c Y ∧ E Y} : ℝ) /
    #{Y : Fin m → Fin n → Bool | Regular a c Y}

/-- The number F(u) of regular tables with u rows, n columns and density one half. -/
def F (n u : ℕ) : ℕ := #{Y : Fin u → Fin n → Bool | Regular (n / 2) (u / 2) Y}

/-- The matrix of signs of a binary table. -/
def signMatrix {u n : ℕ} (Y : Fin u → Fin n → Bool) : Matrix (Fin u) (Fin n) ℝ :=
  Matrix.of fun i j => if Y i j then (1 : ℝ) else -1

/-- Theorem A. The u by n matrix of independent fair signs is given by a uniform binary table. -/
theorem signs {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n u l : ℕ, n₀ ≤ n → 1 ≤ l → l < u → u ≤ n →
    (#{Y : Fin u → Fin n → Bool | (signMatrix Y).rank ≤ u - l} : ℝ) / 2 ^ (u * n) ≤
      (2 : ℝ) ^ (-(1 - ε) * n * l) :=
  _root_.MarginHalf.Answer.signs hε

/-- Lemma 9.1, the two bounds for F(u). -/
theorem counts {n u : ℕ} (hn : Even n) (hu : Even u) (h2 : 2 ≤ u) (h : u ≤ n) :
    (n.choose (n / 2) : ℝ) ^ u * ((u : ℝ) / 2 + 1) ^ (-n : ℤ) ≤ F n u ∧ (F n u : ℝ) ≤ (n.choose (n / 2) : ℝ) ^ u :=
  _root_.MarginHalf.Answer.counts hn hu h2 h

/-- Lemma 9.1, the comparison of F(m) with F(m - 2k). -/
theorem fewer {n m k : ℕ} (hn : Even n) (hm : Even m) (h : m ≤ n) (hk : 2 ≤ m - 2 * k) :
    F n m ≤ n.choose (n / 2) ^ (2 * k) * F n (m - 2 * k) :=
  _root_.MarginHalf.Answer.fewer hn hm h hk

/-- The display after Lemma 9.1. The probability that a table of fair bits is regular. -/
theorem fair_cost {n u : ℕ} (hn : Even n) (hu : Even u) (h2 : 2 ≤ u) (h : u ≤ n) :
    ((n : ℝ) + 1) ^ (-u : ℤ) * ((u : ℝ) / 2 + 1) ^ (-n : ℤ) ≤ (F n u : ℝ) / 2 ^ (u * n) ∧
    ((u : ℝ) + 1) ^ (-(2 * n) : ℤ) ≤ ((n : ℝ) + 1) ^ (-u : ℤ) * ((u : ℝ) / 2 + 1) ^ (-n : ℤ) :=
  _root_.MarginHalf.Answer.fair_cost hn hu h2 h

/-- Proposition 9.2. -/
theorem half_tail {n m k : ℕ} (hn : Even n) (hm : Even m) (h : m ≤ n) (hk : 1 ≤ k) (hk2 : k ≤ m - 2) :
    (n.choose (n / 2) : ℝ) ^ (-k : ℤ) ≤ pr m n (n / 2) (m / 2) (fun Y => k ≤ deficiency Y) :=
  _root_.MarginHalf.Answer.half_tail hn hm h hk hk2

/-- The result of Section 9, the rate at half density for k > (log m)². -/
theorem half_rate {ε : ℝ} (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m n k : ℕ, Even m → Even n → m₀ ≤ m → m ≤ n →
    Real.log m ^ 2 < k → k ≤ m - 2 →
      (n.choose (n / 2) : ℝ) ^ (-((1 + ε) * k)) ≤ pr m n (n / 2) (m / 2) (fun Y => deficiency Y = k) ∧
      pr m n (n / 2) (m / 2) (fun Y => deficiency Y = k) ≤ pr m n (n / 2) (m / 2) (fun Y => k ≤ deficiency Y) ∧
      pr m n (n / 2) (m / 2) (fun Y => k ≤ deficiency Y) ≤ (n.choose (n / 2) : ℝ) ^ (-((1 - ε) * k)) :=
  _root_.MarginHalf.Answer.half_rate hε

end FiniteMath.Verification.MarginHalf
