module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Review.BallsRelativeProof.Final

@[expose] public section

/-! # The ratio of ball sizes, relative to P(H)

Companion to Paper 8, The largest rank balls in regular binary matrices, the paragraph after the proof of
Theorem 3.1. H is the graph of the errors of minimizing signs at a half-full center X and m its matching
number. -/

noncomputable section
namespace FiniteMath.Verification.BallsRelative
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

/-- X₀: two all-one diagonal blocks of side n/2 and zeros elsewhere. -/
def center (n : ℕ) : Table n := fun i j => decide (i.val < n / 2 ↔ j.val < n / 2)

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

/-- The matching number: the largest number of edges of H in distinct rows and distinct columns. -/
def matching {n : ℕ} (H : Finset (Fin n × Fin n)) : ℕ :=
  (H.powerset.filter fun M : Finset (Fin n × Fin n) =>
    Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) ∧ Set.InjOn Prod.snd (M : Set (Fin n × Fin n))).sup card

/-- The letters 0, e₁, ..., e_r. -/
def A (r : ℕ) : Finset (Fin r → ℕ) := insert 0 (univ.image fun i => Pi.single i 1)

/-- The cube {0, 1}^r. -/
def Q (r : ℕ) : Finset (Fin r → ℕ) := Fintype.piFinset fun _ => {0, 1}

/-- The probability that all edges of H get scalar product zero, with independent uniform row letters
from S and column letters from T. -/
def compatible {r a b : ℕ} (S T : Finset (Fin r → ℕ)) (H : Finset (Fin a × Fin b)) : ℝ :=
  (#{p ∈ Fintype.piFinset (fun _ : Fin a => S) ×ˢ Fintype.piFinset (fun _ : Fin b => T) |
      ∀ e ∈ H, p.1 e.1 ⬝ᵥ p.2 e.2 = 0} : ℝ) / ((#S : ℝ) ^ a * (#T : ℝ) ^ b)

/-- P(H): the average over the two orientations. -/
def P {a b : ℕ} (r : ℕ) (H : Finset (Fin a × Fin b)) : ℝ :=
  (compatible (A r) (Q r) H + compatible (Q r) (A r) H) / 2

/-- For m at most a small multiple of n, the estimate (4) holds with an error of relative size m²/n. For
m = o(√n) this tends to zero. -/
theorem relative {r : ℕ} (hr : 1 ≤ r) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ n : ℕ, 1 ≤ n → Even n →
    ∀ X : Table n, Half X → ∀ σ τ : Fin n → ℝ, Minimizing X σ τ → (matching (errors X σ τ) : ℝ) ≤ δ * n →
    |(#(ball r X) : ℝ) / #(ball r (center n)) - P r (errors X σ τ)| ≤
      C * ((matching (errors X σ τ) : ℝ) ^ 2 / n) * P r (errors X σ τ) := _root_.BallsRelative.relative hr

/-- P(H) is at least K_r^(-m) with K_r = (r + 1) 2^r. -/
theorem probability_lower {r n : ℕ} (hr : 1 ≤ r) (H : Finset (Fin n × Fin n)) :
    1 ≤ P r H * (((r : ℝ) + 1) * 2 ^ r) ^ matching H := _root_.BallsRelative.P_low hr H

end FiniteMath.Verification.BallsRelative
