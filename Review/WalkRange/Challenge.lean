module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Fair signs against lazy walks through step probability one eighth

For a real matrix A of rank k with finitely many columns let M be the probability that
independent fair signs hit a target b and Z the probability that independent lazy steps
return to zero. For 0 ≤ p ≤ 1/8 we have M ≤ γ^k Z, where γ is the larger of 1/(2α) and
√(8p) and α = 1 − 4p + 6p². The base is least in every rank, even at target zero. The two
values cross at the only root of 32pα² = 1 in (0, 1/8]. For positive p up to the root
equality holds exactly for independent signed pairs at zero, and past it the inequality
is strict in every positive rank.
-/

noncomputable section
namespace FiniteMath.Verification.WalkRange

open Finset
open scoped Classical

/-- A fair bit takes the two residues modulo two with equal probability. -/
abbrev Bit := ZMod 2

/-- A lazy step either stays put or carries one of the two bits. -/
abbrev Step := Option Bit

/-- The two bit values encode the signs −1 and +1. -/
def sign (x : Bit) : ℤ := 2 * (x.val : ℤ) - 1

/-- The displacement is zero for a stay and the encoded sign otherwise. -/
def jump : Step → ℤ
  | none => 0
  | some x => sign x

/-- Each of the two nonzero displacements has probability p. -/
def weight (p : ℝ) : Step → ℝ
  | none => 1 - 2 * p
  | some _ => p

variable {I : Type} [Fintype I] {N : Type*}

/-- M: probability that A applied to independent fair signs equals b. -/
def signMass (A : Matrix N I ℝ) (b : N → ℝ) : ℝ :=
  (∑ x : I → Bit, if A.mulVec (fun i => (sign (x i) : ℝ)) = b then (1 : ℝ) else 0) /
    2 ^ Fintype.card I

/-- Z: probability that A applied to independent lazy steps equals zero. -/
def lazyMass (p : ℝ) (A : Matrix N I ℝ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if A.mulVec (fun i => (jump (y i) : ℝ)) = 0 then 1 else 0)

/-- α, the probability that two equal lazy steps cancel. -/
def pairMass (p : ℝ) : ℝ := 1 - 4*p + 6*p^2

/-- γ, the larger of the pair ratio and the limit for long lists of equal steps. -/
def base (p : ℝ) : ℝ := max (1 / (2 * pairMass p)) √(8*p)

/-- Up to zeros, the columns form equal or opposite pairs with linearly independent
representatives. The family of pairs may be empty when all columns vanish. -/
def SignedPairs (A : Matrix N I ℝ) : Prop :=
  ∃ (d : ℕ) (e : Fin d × Bool ↪ I),
    LinearIndependent ℝ (fun i => A.col (e (i, false))) ∧
    (∀ i, A.col (e (i, true)) = A.col (e (i, false)) ∨
      A.col (e (i, true)) = -A.col (e (i, false))) ∧
    ∀ j, j ∉ Set.range e → A.col j = 0

variable {p : ℝ}

/-- The comparison for every real matrix and every real target. -/
theorem comparison (hp : 0 ≤ p) (hle : p ≤ 1/8) (A : Matrix N I ℝ) (b : N → ℝ) :
    signMass A b ≤ base p ^ A.rank * lazyMass p A := by
  sorry

/-- The exponent can be the dimension of the span of the columns over the rationals,
which is at least the real rank. -/
theorem rational_dimension (hp : 0 ≤ p) (hle : p ≤ 1/8) (A : Matrix N I ℝ) (b : N → ℝ) :
    A.rank ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) ∧
    signMass A b ≤
      base p ^ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) * lazyMass p A := by
  sorry

/-- At each rank the power of γ is the least upper bound of M/Z over all matrices, with
zero as the target. -/
theorem least_base_at_zero (hp : 0 ≤ p) (hle : p ≤ 1/8) (k : ℕ) :
    IsLUB {r : ℝ | ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      A.rank = k ∧ r = signMass A 0 / lazyMass p A} (base p ^ k) := by
  sorry

/-- The same value is the least upper bound over all matrices and all targets. -/
theorem least_base (hp : 0 ≤ p) (hle : p ≤ 1/8) (k : ℕ) :
    IsLUB {r : ℝ | ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
      A.rank = k ∧ r = signMass A b / lazyMass p A} (base p ^ k) := by
  sorry

/-- The two values cross once. The pair ratio is the larger one up to the crossing
and the limit for long lists from there on. -/
theorem crossing :
    ∃ c : ℝ, (0 < c ∧ c ≤ 1/8 ∧ 32 * c * pairMass c ^ 2 = 1) ∧
      (∀ x : ℝ, 0 < x → x ≤ 1/8 → 32 * x * pairMass x ^ 2 = 1 → x = c) ∧
      0.0452051209056 < c ∧ c < 0.0452051209057 ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ c → base x = 1 / (2 * pairMass x)) ∧
      (∀ x : ℝ, c ≤ x → x ≤ 1/8 → base x = √(8*x)) := by
  sorry

/-- Equality for positive p up to the crossing. -/
theorem equality {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/8) (root : 32 * c * pairMass c ^ 2 = 1)
    (hp : 0 < p) (hle : p ≤ c) (A : Matrix N I ℝ) (b : N → ℝ) :
    signMass A b = base p ^ A.rank * lazyMass p A ↔ b = 0 ∧ SignedPairs A := by
  sorry

/-- Past the crossing the inequality is strict in positive rank. -/
theorem strict {c : ℝ} (hc : 0 < c) (root : 32 * c * pairMass c ^ 2 = 1)
    (above : c < p) (hle : p ≤ 1/8) (A : Matrix N I ℝ) (b : N → ℝ) (hr : 0 < A.rank) :
    signMass A b < base p ^ A.rank * lazyMass p A := by
  sorry

/-- At rank zero equality means that the target is zero. -/
theorem rank_zero (p : ℝ) (A : Matrix N I ℝ) (b : N → ℝ) (hr : A.rank = 0) :
    signMass A b = base p ^ A.rank * lazyMass p A ↔ b = 0 := by
  sorry

end FiniteMath.Verification.WalkRange
