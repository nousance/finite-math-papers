module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Review.BallsConcentrateProof.Final

@[expose] public section

/-! # Forbidden cells cost least on a rectangle

Companion to Paper 8, The largest rank balls in regular binary matrices, the finite parts of Section 4
(proof of Theorem 1.1) and of the proof of Proposition B.1. H is a finite set of cells (edges between
rows and columns). Rows and columns receive independent uniform letters from A = {0, e₁, ..., e_r} and
Q = {0, 1}^r, in one of the two orientations with probability 1/2 each, and P(H) is the probability
that the two letters at every cell of H have scalar product zero. -/

noncomputable section
namespace FiniteMath.Verification.BallsConcentration
open Finset
open scoped Classical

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

/-- Two four-cycles that share row 0 and nothing else. -/
def shared : Finset (Fin 3 × Fin 4) :=
  {(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (0, 3), (2, 2), (2, 3)}

/-- z_j of (6), the value of P on a j × 2 rectangle. -/
def z (r j : ℕ) : ℝ :=
  1 / 2 * ((1 + 3 * r * (1 / 2) ^ j + r * (r - 1) * (1 / 4) ^ j) / (r + 1) ^ 2 +
    ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) *
      ((1 + k) / (r + 1)) ^ j)

/-- The same cells with rows and columns exchanged. -/
def transposed {a b : ℕ} (H : Finset (Fin a × Fin b)) : Finset (Fin b × Fin a) :=
  H.map (Equiv.prodComm _ _).toEmbedding

/-- An eight-cycle. -/
def eight : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 0)}

/-- Two disjoint four-cycles. -/
def squares : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 2), (3, 3)}

/-- If at least j rows contain two cells each, P(H) is at most z_j, with equality exactly for a j × 2
rectangle. -/
theorem rectangle_bound {r a b : ℕ} (hr : 1 ≤ r) {j : ℕ} (hj : 1 ≤ j) (H : Finset (Fin a × Fin b))
    (h : j ≤ #{i | 2 ≤ #{k | (i, k) ∈ H}}) : P r H ≤ z r j ∧
      (P r H = z r j ↔ ∃ (J : Finset (Fin a)) (w w' : Fin b), #J = j ∧ w ≠ w' ∧ H = J ×ˢ {w, w'}) := BallsConc.rectangle_bound hr hj H h

/-- Unbalanced signs: one cell in each of 2j rows, at most j of them in one column. -/
theorem unbalanced {r a b : ℕ} (hr : 1 ≤ r) {j : ℕ} (hj : 1 ≤ j) (H : Finset (Fin a × Fin b))
    (E : Finset (Fin a)) (hE : #E = 2 * j) (u : Fin a → Fin b) (hu : ∀ i ∈ E, (i, u i) ∈ H)
    (load : ∀ k, #{i ∈ E | u i = k} ≤ j) : P r H < z r j := BallsConc.unbalanced hr hj H E hE u hu load

/-- The average over the orientations does not change on transposition. -/
theorem transpose {a b : ℕ} (r : ℕ) (H : Finset (Fin a × Fin b)) : P r (transposed H) = P r H := BallsConc.P_swap r H

/-- Each extra cell reduces the probability strictly. -/
theorem more_cells {r a b : ℕ} (hr : 1 ≤ r) {H H' : Finset (Fin a × Fin b)} (h : H ⊂ H') :
    P r H' < P r H := BallsConc.more_edges hr h

/-- An eight-cycle has probability at most z₂², two disjoint four-cycles have probability z₂², and two
four-cycles sharing just one line have a larger probability. -/
theorem two_cycles {r : ℕ} (hr : 1 ≤ r) :
    P r eight ≤ z r 2 ^ 2 ∧ P r squares = z r 2 ^ 2 ∧ z r 2 ^ 2 < P r shared := ⟨BallsConc.eight_bound hr, BallsConc.squares_value r,
    BallsConc.shared_larger hr⟩

end FiniteMath.Verification.BallsConcentration
