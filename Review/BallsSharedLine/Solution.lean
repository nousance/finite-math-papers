module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Review.BallsSharedLineProof.Shared

@[expose] public section

/-! # Two switches sharing one line against six rows

Companion to Paper 8, The largest rank balls in regular binary matrices, the exact computation in the
proof of Proposition B.1 (the fourth center). Rows and columns receive independent uniform letters from
A = {0, e₁, ..., e_r} and Q = {0, 1}^r, in one of the two orientations with probability 1/2 each. -/

noncomputable section
namespace FiniteMath.Verification.BallsSharedLine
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

/-- f_r. -/
def f (r : ℕ) : ℝ :=
  (2 * r ^ 4 + 57 * r ^ 3 + 402 * r ^ 2 + 883 * r + 512) / (512 * (r + 1) ^ 4)

/-- The probability of the two squares sharing one row is f_r. -/
theorem shared_value (r : ℕ) : P r shared = f r := BallsRect.shared_value r

/-- The difference with z₆, the probability of the 6 × 2 rectangle, multiplied out. -/
theorem difference (r : ℕ) :
    8192 * ((r : ℝ) + 1) ^ 6 * (P r (univ : Finset (Fin 6 × Fin 2)) - f r) =
      r * (6775 + 13031 * r + 1305 * r ^ 2 - 1937 * r ^ 3 - 712 * r ^ 4 - 30 * r ^ 5) := by
  rw [show P r (univ : Finset (Fin 6 × Fin 2)) = BallsRect.z r 6 from BallsRect.rect_value r 6]
  exact BallsRect.z_six r

/-- The 6 × 2 rectangle wins at r = 1, 2 and the shared line wins from r = 3 on. -/
theorem comparison (r : ℕ) (hr : 1 ≤ r) :
    (r ≤ 2 → P r shared < P r (univ : Finset (Fin 6 × Fin 2))) ∧
      (3 ≤ r → P r (univ : Finset (Fin 6 × Fin 2)) < P r shared) := by
  rw [show P r (univ : Finset (Fin 6 × Fin 2)) = BallsRect.z r 6 from BallsRect.rect_value r 6,
    show P r shared = f r from BallsRect.shared_value r]
  exact BallsRect.order_six r hr

end FiniteMath.Verification.BallsSharedLine
