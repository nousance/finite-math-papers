module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Review.BallsRectangleProof.Rect

@[expose] public section

/-! # The probability of a rectangle of forbidden pairs

Companion to Paper 8, The largest rank balls in regular binary matrices, Lemma 4.1. Rows and columns
receive independent uniform letters from the two alphabets A = {0, e₁, ..., e_r} and Q = {0, 1}^r, in
one of the two orientations with probability 1/2 each. P(H) is the probability that the letters at the
two ends of every edge of H have scalar product zero. -/

noncomputable section
namespace FiniteMath.Verification.BallsRectangle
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

/-- z_j of (6). The sum is E ((1 + D) / (r + 1))^j for D binomial with parameters r and 1/4. -/
def z (r j : ℕ) : ℝ :=
  1 / 2 * ((1 + 3 * r * (1 / 2) ^ j + r * (r - 1) * (1 / 4) ^ j) / (r + 1) ^ 2 +
    ∑ k ∈ range (r + 1), (r.choose k : ℝ) * (1 / 4) ^ k * (3 / 4) ^ (r - k) *
      ((1 + k) / (r + 1)) ^ j)

/-- P of the full j × 2 rectangle is z_j. -/
theorem rect_value (r j : ℕ) : P r (univ : Finset (Fin j × Fin 2)) = z r j := BallsRect.rect_value r j

/-- The sequence z_j decreases strictly. -/
theorem z_decreasing {r : ℕ} (hr : 1 ≤ r) : StrictAnti (z r) := BallsRect.z_anti hr

/-- z₂ is the limit of the second ratio in (1). -/
theorem z_two (r : ℕ) : z r 2 = (r ^ 2 + 11 * r + 16) / (16 * (r + 1) ^ 2) := BallsRect.z_two r

end FiniteMath.Verification.BallsRectangle
