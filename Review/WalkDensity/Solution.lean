module

public import Review.WalkMoreProof.Moments
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-!
# The densities of the two Fourier factors

Let U be uniform on [0, 1] and let 0 < p ≤ 1/4. The numbers C = |cos(πU)| and
G = 1 − 4p sin²(πU) have the explicit densities below. For a row of n equal steps,
the n-th moments of C and G bound the fair probability M and give the lazy
probability Z. The ratio of the densities is monotone on their common interval, and
this compares the moments.
-/

noncomputable section
namespace FiniteMath.Verification.WalkDensity

open Filter MeasureTheory Set
open scoped Classical Topology Real

/-- The law of U, uniform on [0, 1]. -/
def uniform : Measure ℝ := volume.restrict (Icc 0 1)

/-- C as a function of U. -/
def fairFactor (u : ℝ) : ℝ := |Real.cos (π * u)|

/-- G as a function of U. -/
def lazyFactor (p u : ℝ) : ℝ := 1 - 4*p*Real.sin (π * u)^2

/-- f_C, supported on [0, 1]. At the end 1 the division by zero gives the value 0. -/
def fairDensity (x : ℝ) : ℝ := if x ∈ Icc 0 1 then 2 / (π * √(1 - x^2)) else 0

/-- f_G, supported on [a, 1] with a = 1 − 4p. At both ends the division by zero gives
the value 0. -/
def lazyDensity (p x : ℝ) : ℝ :=
  if x ∈ Icc (1 - 4*p) 1 then 1 / (π * √((1 - x) * (x - (1 - 4*p)))) else 0

variable {p : ℝ}

/-- The law of |cos(πU)| has the density f_C. -/
theorem fair_law :
    uniform.map fairFactor = volume.withDensity fun x => ENNReal.ofReal (fairDensity x) := WalkMore.fair_law

/-- The law of 1 − 4p sin²(πU) has the density f_G. This holds for every p > 0. -/
theorem lazy_law (hp : 0 < p) :
    uniform.map (lazyFactor p) =
      volume.withDensity fun x => ENNReal.ofReal (lazyDensity p x) := WalkMore.lazy_law hp

/-- On the common interval (a, 1) the ratio f_G/f_C equals ½√((1+x)/(x−a)). It decreases
strictly, to the limit 1/√(8p) at 1. -/
theorem density_ratio (hp : 0 < p) (hle : p ≤ 1/4) :
    (∀ x ∈ Ioo (1 - 4*p) 1,
      lazyDensity p x / fairDensity x = 1/2 * √((1 + x) / (x - (1 - 4*p)))) ∧
    StrictAntiOn (fun x => lazyDensity p x / fairDensity x) (Ioo (1 - 4*p) 1) ∧
    Tendsto (fun x => lazyDensity p x / fairDensity x) (𝓝[<] 1) (𝓝 (1 / √(8*p))) := ⟨fun _ hx => WalkMore.ratio_eq hle hx, WalkMore.ratio_anti hle, WalkMore.ratio_limit hp hle⟩

/-! ### Rows of equal steps -/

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

/-- α, the probability that two equal lazy steps cancel. -/
def pairMass (p : ℝ) : ℝ := 1 - 4*p + 6*p^2

variable {I : Type} [Fintype I]

/-- M: probability that independent fair signs, multiplied by the steps a, add up to b. -/
def signMass (a : I → ℚ) (b : ℝ) : ℝ :=
  (Fintype.card {x : I → Bit // ((∑ i, a i * sign (x i) : ℚ) : ℝ) = b} : ℝ) /
    2 ^ Fintype.card I

/-- Z: probability that independent lazy steps, multiplied by the steps a, add up to 0. -/
def lazyMass (p : ℝ) (a : I → ℚ) : ℝ :=
  ∑ y : I → Step, (∏ i, weight p (y i)) * (if ∑ i, a i * jump (y i) = 0 then 1 else 0)

/-- All nonzero steps have the same absolute value. -/
def EqualSteps (a : I → ℚ) : Prop := ∀ i j, a i ≠ 0 → a j ≠ 0 → |a i| = |a j|

/-- The number of nonzero steps. -/
def length (a : I → ℚ) : ℕ := (Finset.univ.filter fun i => a i ≠ 0).card

/-- E C^n, written with the density. -/
def fairMoment (n : ℕ) : ℝ := ∫ x, x^n * fairDensity x

/-- E G^n, written with the density. -/
def lazyMoment (p : ℝ) (n : ℕ) : ℝ := ∫ x, x^n * lazyDensity p x

/-- M ≤ E C^n at every target, with equality for even n at target zero, and Z = E G^n. -/
theorem masses (hp : 0 < p) (a : I → ℚ) (b : ℝ) (equal : EqualSteps a) :
    signMass a b ≤ fairMoment (length a) ∧
    (Even (length a) → signMass a 0 = fairMoment (length a)) ∧
    lazyMass p a = lazyMoment p (length a) := WalkMore.rows hp a b fun i j => equal i j

private theorem constant_nonneg (p : ℝ) : 0 ≤ min (2 * pairMass p) (1 / √(8*p)) :=
  le_min (mul_pos two_pos (WalkMore.pairMass_pos p)).le (by positivity)

/-- With D = min(2α, 1/√(8p)), the difference f_G − D f_C is nonpositive below a and
positive on (a, 1). -/
theorem density_sign (hp : 0 < p) (hle : p ≤ 1/4) :
    let D := min (2 * pairMass p) (1 / √(8*p))
    (∀ x < 1 - 4*p, lazyDensity p x - D * fairDensity x ≤ 0) ∧
    ∀ x ∈ Ioo (1 - 4*p) 1, 0 < lazyDensity p x - D * fairDensity x := ⟨fun _ hx => WalkMore.below p (constant_nonneg p) hx,
    fun _ hx => WalkMore.above hp hle (min_le_right _ _) hx⟩

/-- The comparison of moments for n > 2. -/
theorem moment_gap (hp : 0 < p) (hle : p ≤ 1/4) {n : ℕ} (hn : 2 < n) :
    let D := min (2 * pairMass p) (1 / √(8*p))
    (1 - 4*p)^(n-2) * (lazyMoment p 2 - D * fairMoment 2) <
      lazyMoment p n - D * fairMoment n ∧
    lazyMoment p 2 - D * fairMoment 2 = pairMass p - D/2 ∧
    0 ≤ (1 - 4*p)^(n-2) * (pairMass p - D/2) := by
  intro D
  have h : lazyMoment p 2 - D * fairMoment 2 = pairMass p - D/2 := by
    have h1 : fairMoment 2 = 1/2 := (WalkMore.second hp).1
    have h2 : lazyMoment p 2 = pairMass p := (WalkMore.second hp).2
    rw [h1, h2]
    ring
  refine ⟨WalkMore.gap hp hle (constant_nonneg p) (min_le_right _ _) hn, h, ?_⟩
  have h1 : D ≤ 2 * pairMass p := min_le_left _ _
  exact mul_nonneg (pow_nonneg (by linarith) _) (by linarith)

/-- The ratio of the moments tends to 1/√(8p). -/
theorem moment_ratio (hp : 0 < p) (hle : p ≤ 1/4) :
    Tendsto (fun n => lazyMoment p n / fairMoment n) atTop (𝓝 (1 / √(8*p))) := WalkMore.moments_limit hp hle

end FiniteMath.Verification.WalkDensity
