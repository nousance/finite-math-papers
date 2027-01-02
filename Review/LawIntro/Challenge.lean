module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Card

@[expose] public section

/-! Paper 2 extends Conjecture 1.3 of Jain, Sah and Sawhney (1.2 in arXiv v1) to complex entries
in Section 1.1. Section 1.2 shows that the error in display (3) need not be uniform as the weights approach
equality. The intentional placeholders are confined to this statement file. The statements were
prepared by the same project as the proofs. -/

noncomputable section
namespace FiniteMath.Verification.LawIntro
open MeasureTheory Finset Filter Matrix
open scoped Classical Topology

/-! ## The inequality for complex entries -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The probability that the complex matrix has a kernel of dimension at least `k`. The entries are independent
copies of `ξ`, one for each pair of indices. -/
def corankTail (P : Measure Ω) (ξ : Ω → ℂ) (n k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin n × Fin n => P).real
    {x | k ≤ Module.finrank ℂ (LinearMap.ker (Matrix.of (fun i j => ξ (x (i,j)))).mulVecLin)}

/-- The probability that `k+1` independent copies of `ξ` agree. -/
def collision (P : Measure Ω) (ξ : Ω → ℂ) (k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin (k+1) => P).real {x | ∀ i j, ξ (x i) = ξ (x j)}

/-- The inequality for a complex random variable `ξ` with finitely many values. The law may have a single value. -/
theorem complex_inequality (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℂ) (hξ : Measurable ξ)
    (hf : ∃ S : Finset ℂ, ∀ᵐ ω ∂P, ξ ω ∈ S) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      corankTail P ξ n k ≤ (P.real {ω | ξ ω = 0} + ε)^(k*n) + (collision P ξ k + ε)^n := by
  sorry

/-! ## The error in display (3) -/

variable {F : Type*} [Field F] {ι : Type} [Fintype ι]

/-- The probability of rank at most `n-k`. -/
def tail (a : ι → F) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) ι, if (X.map a).rank + k ≤ n then ∏ i, ∏ j, w (X i j) else 0

/-- The probability of rank exactly `n-k`. -/
def exactMass (a : ι → F) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) ι, if (X.map a).rank + k = n then ∏ i, ∏ j, w (X i j) else 0

/-- The probability of the letter zero. -/
def zeroMass (a : ι → F) (w : ι → ℝ) : ℝ := ∑ i, if a i = 0 then w i else 0

/-- The group `Γ` of the scalars that preserve the law. -/
def lawGroup (a : ι → F) (w : ι → ℝ) : Set F :=
  {t | t ≠ 0 ∧ ∃ σ : ι ≃ ι, (∀ i, w (σ i) = w i) ∧ ∀ i, a (σ i) = t * a i}

/-- The two leading terms in display (3). -/
def leading (a : ι → F) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  2 * (n.choose k : ℝ) * zeroMass a w^(n*k) +
    2 * (Set.ncard (lawGroup a w) : ℝ)^k * (n.choose (k+1) : ℝ) * (∑ i, w i^(k+1))^n

/-- The base `M_k`. -/
def base (a : ι → F) (w : ι → ℝ) (k : ℕ) : ℝ := max (zeroMass a w^k) (∑ i, w i^(k+1))

/-- For the letters `0` and `1` and every `k ≥ 2`, the error is not even `O(M_k^n)` uniformly for nonuniform laws
near the fair one. For each constant `K` and all large `n` there is a nonuniform law, as close to the fair one as we
like, for which the error exceeds `K M_k^n`. -/
theorem error_not_uniform (k : ℕ) (hk : 2 ≤ k) (K δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ w 0 ≠ w 1 ∧ (∀ i, |w i - 1/2| < δ) ∧
      K * base (![0,1] : Fin 2 → ℂ) w k^n <
        |tail (![0,1] : Fin 2 → ℂ) w k n - leading (![0,1] : Fin 2 → ℂ) w k n| ∧
      K * base (![0,1] : Fin 2 → ℂ) w k^n <
        |exactMass (![0,1] : Fin 2 → ℂ) w k n - leading (![0,1] : Fin 2 → ℂ) w k n| := by
  sorry

/-- So no saving `γ`, constant `C` and cutoff `n₀` work for all nonuniform laws on `0` and `1` at once, neither for
the tail nor for exact corank. -/
theorem no_common_saving (k : ℕ) (hk : 2 ≤ k) :
    (¬∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : Fin 2 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      w 0 ≠ w 1 → |tail (![0,1] : Fin 2 → ℂ) w k n - leading (![0,1] : Fin 2 → ℂ) w k n| ≤
        C * (base (![0,1] : Fin 2 → ℂ) w k^n * Real.exp (-γ * n))) ∧
    ¬∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : Fin 2 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      w 0 ≠ w 1 → |exactMass (![0,1] : Fin 2 → ℂ) w k n - leading (![0,1] : Fin 2 → ℂ) w k n| ≤
        C * (base (![0,1] : Fin 2 → ℂ) w k^n * Real.exp (-γ * n)) := by
  sorry

end FiniteMath.Verification.LawIntro
