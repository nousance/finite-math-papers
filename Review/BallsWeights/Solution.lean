module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Review.BallsWeightsProof.Answer

@[expose] public section

/-! # Restoring the line sums

Companion to Paper 8, The largest rank balls in regular binary matrices, Theorem 3.1. The order n is even
and every line of the center X has exactly n/2 ones. H is the bipartite graph of the errors of two
minimizing sign lists and m is its matching number. The two results on binary scalar products that the
paper cites are proved in Paper 5 and are not assumed here. -/

noncomputable section
namespace FiniteMath.Verification.BallsWeights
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

/-- Theorem 3.1, display (4). The constants depend on r only. -/
theorem ratio {r : ℕ} (hr : 1 ≤ r) : ∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → Even n → ∀ X : Table n, Half X →
    ∀ σ τ : Fin n → ℝ, Minimizing X σ τ →
    |(#(ball r X) : ℝ) / #(ball r (center n)) - P r (errors X σ τ)| ≤
      C * Real.exp (-(c * matching (errors X σ τ))) / n := (_root_.BallsWeights.answer hr).1

/-- Theorem 3.1, the two inequalities. -/
theorem ratio_bounds {r : ℕ} (hr : 1 ≤ r) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → Even n →
    ∀ X : Table n, Half X → ∀ σ τ : Fin n → ℝ, Minimizing X σ τ →
    c * Real.exp (-(C * matching (errors X σ τ))) ≤ (#(ball r X) : ℝ) / #(ball r (center n)) ∧
    (#(ball r X) : ℝ) / #(ball r (center n)) ≤ C * Real.exp (-(c * matching (errors X σ τ))) := (_root_.BallsWeights.answer hr).2

/-- X₀ is half full. -/
theorem center_half {n : ℕ} (ev : Even n) : Half (center n) := _root_.BallsWeights.center_half ev

end FiniteMath.Verification.BallsWeights
