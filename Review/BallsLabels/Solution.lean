module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Review.BallsFamiliesProof.Labels

@[expose] public section

/-! # Counting by labels

Companion to Paper 8, The largest rank balls in regular binary matrices, display (5). The rows and the
columns get independent uniform letters, in one of the two orientations with probability 1/2 each. U is the
event that the two signed sums of letters vanish, V the event that every error gets scalar product zero. -/

noncomputable section
namespace FiniteMath.Verification.BallsLabels
open Finset Matrix
open scoped Classical

abbrev Table (n : ℕ) := Fin n → Fin n → Bool

/-- Y - X as a real matrix. -/
def difference {n : ℕ} (Y X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if Y i j then (1 : ℝ) else 0) - if X i j then (1 : ℝ) else 0

/-- The tables with the individual line sums of X at rank distance at most r from X. Their number
is B_r(X). -/
def ball {n : ℕ} (r : ℕ) (X : Table n) : Finset (Table n) :=
  {Y : Table n | (∀ i, #{j | Y i j = true} = #{j | X i j = true}) ∧
    (∀ j, #{i | Y i j = true} = #{i | X i j = true}) ∧ (difference Y X).rank ≤ r}

/-- Every line is half full. -/
def Half {n : ℕ} (X : Table n) : Prop :=
  (∀ i, 2 * #{j | X i j = true} = n) ∧ ∀ j, 2 * #{i | X i j = true} = n

/-- S = 1 - 2X. -/
def signs {n : ℕ} (X : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 - 2 * if X i j then (1 : ℝ) else 0

/-- A list of signs. -/
def Signs {n : ℕ} (σ : Fin n → ℝ) : Prop := ∀ i, σ i = 1 ∨ σ i = -1

/-- The errors, which are the edges of H. -/
def errors {n : ℕ} (X : Table n) (σ τ : Fin n → ℝ) : Finset (Fin n × Fin n) :=
  {p | signs X p.1 p.2 ≠ σ p.1 * τ p.2}

/-- Two sign lists with the least number of errors. -/
def Minimizing {n : ℕ} (X : Table n) (σ τ : Fin n → ℝ) : Prop :=
  Signs σ ∧ Signs τ ∧ ∀ σ' τ', Signs σ' → Signs τ' → #(errors X σ τ) ≤ #(errors X σ' τ')

/-- The letters 0, e₁, ..., e_r. -/
def A (r : ℕ) : Finset (Fin r → ℕ) := insert 0 (univ.image fun i => Pi.single i 1)

/-- The cube {0, 1}^r. -/
def Q (r : ℕ) : Finset (Fin r → ℕ) := Fintype.piFinset fun _ => {0, 1}

/-- The probability of U and V with row letters from S and column letters from T. -/
def joint {r n : ℕ} (S T : Finset (Fin r → ℕ)) (H : Finset (Fin n × Fin n)) (σ τ : Fin n → ℝ) : ℝ :=
  (#{p ∈ Fintype.piFinset (fun _ : Fin n => S) ×ˢ Fintype.piFinset (fun _ : Fin n => T) |
      (∀ a, ∑ i, σ i * (p.1 i a : ℝ) = 0) ∧ (∀ a, ∑ j, τ j * (p.2 j a : ℝ) = 0) ∧
        ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0} : ℝ) / ((#S : ℝ) ^ n * (#T : ℝ) ^ n)

/-- pr(U and V): the average over the two orientations. -/
def prUV {n : ℕ} (r : ℕ) (H : Finset (Fin n × Fin n)) (σ τ : Fin n → ℝ) : ℝ :=
  (joint (A r) (Q r) H σ τ + joint (Q r) (A r) H σ τ) / 2

/-- (2 - 1[r = 1]) / r! times K_r^n with K_r = (r + 1) 2^r. -/
def scale (r n : ℕ) : ℝ := (2 - if r = 1 then 1 else 0) / r.factorial * (((r : ℝ) + 1) * 2 ^ r) ^ n

/-- Display (5): B_r(X) is scale r n times pr(U and V) + O(e^(-cn)), uniformly in the half-full center X. -/
theorem labels {r : ℕ} (hr : 1 ≤ r) : ∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ X : Table n, Half X →
    ∀ σ τ : Fin n → ℝ, Minimizing X σ τ →
    |(#(ball r X) : ℝ) - scale r n * prUV r (errors X σ τ) σ τ| ≤ scale r n * (C * Real.exp (-(c * n))) := by
  obtain ⟨C, c, c0, h⟩ := _root_.BallsFamilies.display hr
  exact ⟨C, c, c0, fun n X _ σ τ mn => h n X σ τ mn⟩

end FiniteMath.Verification.BallsLabels
