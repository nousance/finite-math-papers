module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.UniformOn

public import FiniteMath.FiniteLaw.JSSClientLog
public import FiniteMath.FiniteLaw.JSSExact

@[expose] public section

/-!
# Fixed corank for independent entries with a finite law

The first theorem proves Conjecture 1.3 of Jain, Sah and Sawhney, *Rank deficiency of
random matrices* (Conjecture 1.2 in arXiv v1). The next two give the exponential
base and its logarithm. Each matrix entry is an independent copy of a
measurable real variable ξ, with arbitrary finite essential range. The law
and the positive integer k are fixed while the side length n grows.

The final three statements use the equivalent product weight description
over any field with a rational algebra structure. They include comparisons
of exact deficiency with the full tail for laws with at least two atoms.
-/

noncomputable section
namespace FiniteMath.Review.FiniteLaw

open MeasureTheory Filter Finset
open scoped Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Probability that the real matrix has kernel dimension at least k.
Each ordered pair of indices samples its own independent outcome. -/
def tail (P : Measure Ω) (ξ : Ω → ℝ) (n k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin n × Fin n => P).real
    {x | k ≤ Module.finrank ℝ
      (LinearMap.ker (Matrix.of (fun i j => ξ (x (i,j)))).mulVecLin)}

/-- Probability that k+1 independent draws agree, including at zero. -/
def collision (P : Measure Ω) (ξ : Ω → ℝ) (k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin (k+1) => P).real {x | ∀ i j, ξ (x i) = ξ (x j)}

variable (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)

/-- For each fixed ε > 0, the two exponential terms bound the entire tail
from some matrix size on. The cutoff may depend on the law, k and ε. -/
theorem conjecture_1_2 (hξ : Measurable ξ) (hf : ∃ S : Finset ℝ, ∀ᵐ ω ∂P, ξ ω ∈ S)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      tail P ξ n k ≤ (P.real {ω | ξ ω = 0} + ε)^(k*n) + (collision P ξ k + ε)^n := by
  exact JSSClient.variable_bound P ξ hξ hf k hk ε hε

/-- The limiting nth root selects the larger of the two bases, including ties. -/
theorem real_rate (hξ : Measurable ξ) (hf : ∃ S : Finset ℝ, ∀ᵐ ω ∂P, ξ ω ∈ S)
    (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => tail P ξ n k ^ (n : ℝ)⁻¹) atTop
      (𝓝 (max (P.real {ω | ξ ω = 0} ^ k) (collision P ξ k))) := by
  exact JSSClient.variable_limit P ξ hξ hf k hk

/-- Natural logarithm of the probability divided by the side length. -/
theorem log_rate (hξ : Measurable ξ) (hf : ∃ S : Finset ℝ, ∀ᵐ ω ∂P, ξ ω ∈ S)
    (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => Real.log (tail P ξ n k) / (n : ℝ)) atTop
      (𝓝 (Real.log (max (P.real {ω | ξ ω = 0} ^ k) (collision P ξ k)))) := by
  exact JSSClient.variable_log_limit P ξ hξ hf k hk

variable {F : Type*} [Field F] {ι : Type} [Fintype ι]

/-- Tail probability for an alphabet a with weights w, using rank in F. -/
def weightedTail (a : ι → F) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) ι,
    if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0

/-- Probability of losing exactly k dimensions in the same model. -/
def exactMass (a : ι → F) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) ι,
    if (X.map a).rank + k = n then ∏ i, ∏ j, w (X i j) else 0

variable [Algebra ℚ F]

/-- A fixed law on a finite set of distinct letters may have a single atom. -/
theorem weighted_rate (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => weightedTail a w k n ^ (n : ℝ)⁻¹) atTop
      (𝓝 (max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1)))) := by
  exact JSS.fixed_corank_limit a ha w hpos hsum k hk

variable [Nontrivial ι]

/-- For at least two atoms the relative gap decays exponentially, including k=0. -/
theorem relative_gap (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ n : ℕ in atTop,
      (1-c^n) * weightedTail a w k n ≤ exactMass a w k n ∧
        exactMass a w k n ≤ weightedTail a w k n := by
  exact JSS.exact_corank_relative a ha w hpos hsum k

/-- At positive fixed deficiency the exact probability has the same base. -/
theorem exact_rate (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => exactMass a w k n ^ (n : ℝ)⁻¹) atTop
      (𝓝 (max ((∑ i, if a i = 0 then w i else 0)^k) (∑ i, w i^(k+1)))) := by
  exact JSS.exact_corank_limit a ha w hpos hsum k hk

end FiniteMath.Review.FiniteLaw
