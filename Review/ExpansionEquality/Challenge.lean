module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.Equality

open Filter Finset Module Topology
open scoped Classical

/-!
# Equality in the lazy return bound

A fair sign has values +1 and −1 with equal probabilities. A lazy step
has probabilities p at each of +1 and −1 and stays at zero otherwise.
We count distinct subspaces on fixed labels, including their signs.
-/

abbrev Space (m : ℕ) := Submodule ℝ (Fin m → ℝ)

variable {m : ℕ}

def signs (y : Fin m → Bool) : Fin m → ℝ := fun i => if y i then 1 else -1

def fair (V : Space m) : ℝ :=
  (((univ : Finset (Fin m → Bool)).filter fun y => signs y ∈ V).card : ℝ) / 2^m

def mass (p : ℝ) (V : Space m) : ℝ :=
  ∑ y : Fin m → Fin 3, if (fun i => ![(0:ℝ),1,-1] (y i)) ∈ V
    then ∏ i, ![1-2*p,p,p] (y i) else 0

def active (V : Space m) : Finset (Fin m) :=
  univ.filter fun i => Pi.single i (1:ℝ) ∉ V

/-- Enumerate the distinct spans of subsets of the cube and retain
the codimension-k spaces with maximal fair sign mass. -/
def maximizers (m k : ℕ) : Finset (Space m) :=
  let spaces := (univ : Finset (Finset (Fin m → Bool))).image
    fun S : Finset (Fin m → Bool) => Submodule.span ℝ (signs '' (S : Set (Fin m → Bool)))
  spaces.filter fun V => finrank ℝ V + k = m ∧ fair V = (1/2:ℝ)^k

/-- The return probability of a single signed pair. -/
def pairMass (p : ℝ) := 1 - 4*p + 6*p^2

def attaining (m k : ℕ) (p : ℝ) : Finset (Space m) :=
  (maximizers m k).filter fun V => mass p V = pairMass p ^ k

def remaining (m k : ℕ) (p : ℝ) : Finset (Space m) :=
  (maximizers m k).filter fun V => pairMass p ^ k < mass p V

/-- The number using all s specified labels. -/
def fullCount (k s : ℕ) : ℕ :=
  ((maximizers s k).filter fun V => active V = univ).card

/-- The next support below the equality cases. -/
def nextCount (m k : ℕ) (p : ℝ) : ℕ :=
  ((remaining m k p).filter fun V => (active V).card = 2*k-1).card

/-- The pivot bound, completeness of the enumeration and the comparison
with the lazy law hold for every real subspace. -/
theorem sign_sections :
    ∀ (m k : ℕ) (V : Space m), finrank ℝ V + k = m →
      fair V ≤ (1/2:ℝ)^k ∧
      (V ∈ maximizers m k ↔ fair V = (1/2:ℝ)^k) ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1/32 → (2 * pairMass p)^k * fair V ≤ mass p V := by
  sorry

/-- With zero target, equality for a real matrix detects both maximal
fair hit probability and exactly two nonzero columns per unit of rank.
No saturation assumption is made on the input matrix. -/
theorem matrix_equality :
    ∀ {N : Type*} (m : ℕ) (A : Matrix N (Fin m) ℝ) (p : ℝ), 0 < p → p ≤ 1/32 →
      let V := LinearMap.ker A.mulVecLin
      (2 * pairMass p)^A.rank * fair V = mass p V ↔
        fair V = (1/2:ℝ)^A.rank ∧
        (univ.filter fun i => A.col i ≠ 0).card = 2 * A.rank := by
  sorry

/-- Within the fair maximizers only the number of active labels
determines whether the lazy bound is sharp. -/
theorem intrinsic_equality :
    ∀ (m k : ℕ) (V : Space m), V ∈ maximizers m k →
      ∀ p : ℝ, 0 < p → p ≤ 1/32 →
        pairMass p ^ k ≤ mass p V ∧
        (mass p V = pairMass p ^ k ↔ (active V).card = 2*k) ∧
        (pairMass p ^ k < mass p V ↔ (active V).card < 2*k) := by
  sorry

/-- At zero every fair maximizer gives equality. At positive parameters
the number of equality cases is the falling factorial of order 2k at m
divided by k!. -/
theorem attainment_count :
    ∀ m k : ℕ, attaining m k 0 = maximizers m k ∧ remaining m k 0 = ∅ ∧
      ∀ p : ℝ, 0 < p → p ≤ 1/32 →
        (attaining m k p).card * k.factorial = m.descFactorial (2*k) := by
  sorry

/-- Every strict case is counted once by choosing its active labels.
The two counts together recover the signed partition number. -/
theorem complement_count :
    ∀ (m k : ℕ) (p : ℝ), 0 < p → p ≤ 1/32 →
      (remaining m k p).card = ∑ s ∈ range (2*k), m.choose s * fullCount k s ∧
      (attaining m k p).card + (remaining m k p).card =
        if k ≤ m then 2^k * Nat.stirlingSecond m (m-k) else 0 := by
  sorry

/-- For defect at least two, all but a vanishing proportion of the
strict cases use precisely 2k−1 labels. Their finite count is exact. -/
theorem next_support :
    ∀ (k : ℕ) (p : ℝ), 2 ≤ k → 0 < p → p ≤ 1/32 →
      (∀ m : ℕ, 3 * (k-2).factorial * nextCount m k p = 2 * m.descFactorial (2*k-1)) ∧
      Tendsto (fun m : ℕ => (nextCount m k p : ℝ) / (remaining m k p).card)
        atTop (𝓝 1) := by
  sorry

/-- The two leading orders hold even for parameters tending to zero
through positive values, with no lower bound on their rate of decay. -/
theorem count_limits :
    ∀ (k : ℕ) (p : ℕ → ℝ), (∀ᶠ m in atTop, 0 < p m ∧ p m ≤ 1/32) →
      Tendsto (fun m : ℕ => ((attaining m k (p m)).card : ℝ) / (m:ℝ)^(2*k))
        atTop (𝓝 (1 / (k.factorial:ℝ))) ∧
      Tendsto (fun m : ℕ => ((remaining m k (p m)).card : ℝ) / (m:ℝ)^(2*k))
        atTop (𝓝 0) ∧
      (2 ≤ k → Tendsto (fun m : ℕ =>
        ((remaining m k (p m)).card : ℝ) / (m:ℝ)^(2*k-1))
        atTop (𝓝 (2 / (3 * ((k-2).factorial:ℝ))))) := by
  sorry

/-- The proportion of equality cases has a uniform first correction
throughout the positive interval. -/
theorem uniform_proportion :
    ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ 1/32 →
      |(m:ℝ) * (1 - ((attaining m k p).card : ℝ) / (maximizers m k).card) -
        2 * k * ((k:ℝ)-1) / 3| < ε := by
  sorry

end FiniteMath.Boundary.Verification.Equality
end
