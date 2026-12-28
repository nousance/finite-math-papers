module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-!
# Where long lists of equal steps beat pairs

A single row has nonzero entries of one common size, with any signs and any extra
zeros. Compare the probability M that fair signs hit a target with the probability Z
that lazy steps return to zero. A pair of equal steps gives M/Z = 1/(2α), where
α = 1 − 4p + 6p². Long lists of even length approach √(8p). For step probabilities
up to 1/4 no such row does better than the larger of the two values. The second one
overtakes the first at the only root in (0, 1/4] of 32p(1 − 4p + 6p²)² = 1.
-/

noncomputable section
namespace FiniteMath.Verification.WalkCrossing

open Filter Finset
open scoped Classical Topology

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

variable {I N : Type} [Fintype I]

/-- M: probability that A applied to independent fair signs equals b. -/
def signMass (A : Matrix N I ℚ) (b : N → ℚ) : ℝ :=
  (∑ x : I → Bit, if A.mulVec (fun i => (sign (x i) : ℚ)) = b then (1 : ℝ) else 0) /
    2 ^ Fintype.card I

/-- Z: probability that A applied to independent lazy steps equals zero. -/
def lazyMass (p : ℝ) (A : Matrix N I ℚ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) *
    (if A.mulVec (fun i => (jump (y i) : ℚ)) = 0 then 1 else 0)

/-- α, the probability that two equal lazy steps cancel. -/
def pairMass (p : ℝ) : ℝ := 1 - 4*p + 6*p^2

/-- All nonzero entries of the row have the same absolute value. -/
def EqualSteps (A : Matrix Unit I ℚ) : Prop :=
  ∀ i j, A () i ≠ 0 → A () j ≠ 0 → |A () i| = |A () j|

/-- The number of nonzero steps in a row. -/
def length (A : Matrix Unit I ℚ) : ℕ := (univ.filter fun i => A () i ≠ 0).card

/-- One row of n ones. -/
def ones (n : ℕ) : Matrix Unit (Fin n) ℚ := Matrix.of fun _ _ => 1

/-- k independent copies of a row of n ones. -/
def copies (k n : ℕ) : Matrix (Fin k) (Fin k × Fin n) ℚ :=
  Matrix.of fun i j => if i = j.1 then 1 else 0

/-- The left side of the equation 32p(1 − 4p + 6p²)² = 1. -/
def balance (p : ℝ) : ℝ := 32 * p * (1 - 4*p + 6*p^2)^2

variable {p : ℝ}

/-- The least upper bound of M/Z over all lengths n ≥ 1, signs, zeros and targets. -/
theorem supremum (hp : 0 < p) (hle : p ≤ 1/4) :
    IsLUB {r : ℝ | ∃ (m : ℕ) (A : Matrix Unit (Fin m) ℚ) (b : Unit → ℚ),
        EqualSteps A ∧ 1 ≤ length A ∧ r = signMass A b / lazyMass p A}
      (max (1 / (2 * pairMass p)) (√(8*p))) := by
  sorry

/-- A pair attains the first value. -/
theorem pair_value (p : ℝ) :
    signMass (ones 2) 0 / lazyMass p (ones 2) = 1 / (2 * pairMass p) := by
  sorry

/-- The second value is the limit for even lengths at target zero. -/
theorem even_limit (hp : 0 < p) (hle : p ≤ 1/4) :
    Tendsto (fun m : ℕ => signMass (ones (2*m)) 0 / lazyMass p (ones (2*m))) atTop
      (𝓝 √(8*p)) := by
  sorry

/-- More than two nonzero steps never attain the least upper bound. -/
theorem strict_beyond_two (hp : 0 < p) (hle : p ≤ 1/4) (A : Matrix Unit I ℚ) (b : Unit → ℚ)
    (equal : EqualSteps A) (long : 2 < length A) :
    signMass A b / lazyMass p A < max (1 / (2 * pairMass p)) (√(8*p)) := by
  sorry

/-- The equation has exactly one solution in (0, 1/4], with the stated enclosure. -/
theorem crossing :
    ∃ c : ℝ, (0 < c ∧ c ≤ 1/4 ∧ balance c = 1) ∧
      (∀ x : ℝ, 0 < x → x ≤ 1/4 → balance x = 1 → x = c) ∧
      0.0452051209056 < c ∧ c < 0.0452051209057 := by
  sorry

/-- The left side first increases and then decreases, according to the sign of
1 − 12p + 30p², and ends at 9/8. -/
theorem shape :
    (∀ x : ℝ, HasDerivAt balance (32 * pairMass x * (1 - 12*x + 30*x^2)) x ∧ 0 < pairMass x) ∧
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧
      (∀ x : ℝ, 0 ≤ x → x < r → 0 < 1 - 12*x + 30*x^2) ∧
      (∀ x : ℝ, r < x → x ≤ 1/4 → 1 - 12*x + 30*x^2 < 0) ∧
      StrictMonoOn balance (Set.Icc 0 r) ∧ StrictAntiOn balance (Set.Icc r (1/4)) ∧
      balance (1/4) = 9/8 := by
  sorry

/-- Past the crossing every sufficiently long even list of equal steps violates the
bound 2αM ≤ Z at target zero. -/
theorem failure {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/4) (root : balance c = 1)
    (above : c < p) (hle : p ≤ 1/4) :
    ∀ᶠ m : ℕ in atTop,
      lazyMass p (ones (2*m)) < 2 * pairMass p * signMass (ones (2*m)) 0 := by
  sorry

/-- Independent copies violate the bound in every positive rank. -/
theorem failure_in_rank {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/4) (root : balance c = 1)
    (above : c < p) (hle : p ≤ 1/4) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k → (copies k (2*m)).rank = k ∧
      lazyMass p (copies k (2*m)) < (2 * pairMass p)^k * signMass (copies k (2*m)) 0 := by
  sorry

/-- For rows of equal steps the bound of the main theorem holds exactly up to the crossing. -/
theorem exact_range {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/4) (root : balance c = 1)
    (hp : 0 < p) (hle : p ≤ 1/4) :
    (∀ (m : ℕ) (A : Matrix Unit (Fin m) ℚ) (b : Unit → ℚ), EqualSteps A →
      (2 * pairMass p)^A.rank * signMass A b ≤ lazyMass p A) ↔ p ≤ c := by
  sorry

/-- The size of the violation for 1024 steps at p = 1/22. -/
theorem long_example :
    1.00048 < 2 * pairMass (1/22) * signMass (ones 1024) 0 / lazyMass (1/22) (ones 1024) ∧
    2 * pairMass (1/22) * signMass (ones 1024) 0 / lazyMass (1/22) (ones 1024) < 1.00049 := by
  sorry

/-- At p = 1/22 the first positive even length violating the bound at zero is 734. -/
theorem first_even :
    IsLeast {n : ℕ | 0 < n ∧ Even n ∧
      lazyMass (1/22) (ones n) < 2 * pairMass (1/22) * signMass (ones n) 0} 734 := by
  sorry

end FiniteMath.Verification.WalkCrossing
