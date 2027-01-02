module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Card
public import Review.LawIntroProof.Complex
public import Review.LawIntroProof.Uniform

@[expose] public section

/-! Paper 2 extends Conjecture 1.3 of Jain, Sah and Sawhney (1.2 in arXiv v1) to complex entries
in Section 1.1. Section 1.2 shows that the error in display (3) need not be uniform as the weights approach
equality. The proofs are in the modules of `LawIntroProof`. This file does not import the
statement file. -/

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
      corankTail P ξ n k ≤ (P.real {ω | ξ ω = 0} + ε)^(k*n) + (collision P ξ k + ε)^n :=
  JSS.Intro.variable_bound P ξ hξ hf k hk ε hε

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

theorem zeroMass_eq (w : Fin 2 → ℝ) : zeroMass (![0,1] : Fin 2 → ℂ) w = w 0 := by
  simp [zeroMass]

theorem base_eq (w : Fin 2 → ℝ) (k : ℕ) : base (![0,1] : Fin 2 → ℂ) w k = JSS.Intro.baseW w k := by
  unfold base JSS.Intro.baseW
  rw [zeroMass_eq,Fin.sum_univ_two]

theorem leading_eq {w : Fin 2 → ℝ} (h : w 0 ≠ w 1) (k n : ℕ) :
    leading (![0,1] : Fin 2 → ℂ) w k n = JSS.Intro.leadW w k n := by
  unfold leading JSS.Intro.leadW
  have : Set.ncard (lawGroup (![0,1] : Fin 2 → ℂ) w) = 1 := by
    unfold lawGroup
    rw [JSS.Intro.group_unequal h,Set.ncard_singleton]
  rw [zeroMass_eq,Fin.sum_univ_two,this]
  simp

/-- For the letters `0` and `1` and every `k ≥ 2`, the error is not even `O(M_k^n)` uniformly for nonuniform laws
near the fair one. For each constant `K` and all large `n` there is a nonuniform law, as close to the fair one as we
like, for which the error exceeds `K M_k^n`. -/
theorem error_not_uniform (k : ℕ) (hk : 2 ≤ k) (K δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ w 0 ≠ w 1 ∧ (∀ i, |w i - 1/2| < δ) ∧
      K * base (![0,1] : Fin 2 → ℂ) w k^n <
        |tail (![0,1] : Fin 2 → ℂ) w k n - leading (![0,1] : Fin 2 → ℂ) w k n| ∧
      K * base (![0,1] : Fin 2 → ℂ) w k^n <
        |exactMass (![0,1] : Fin 2 → ℂ) w k n - leading (![0,1] : Fin 2 → ℂ) w k n| := by
  filter_upwards [JSS.Intro.error_large hk K δ hδ] with n h
  obtain ⟨w,h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨w,h1,by rw [Fin.sum_univ_two]; exact h2,h3,h4,?_,?_⟩
  · rw [base_eq,leading_eq h3]; exact h5
  · rw [base_eq,leading_eq h3]; exact h6

/-- So no saving `γ`, constant `C` and cutoff `n₀` work for all nonuniform laws on `0` and `1` at once, neither for
the tail nor for exact corank. -/
theorem no_common_saving (k : ℕ) (hk : 2 ≤ k) :
    (¬∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : Fin 2 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      w 0 ≠ w 1 → |tail (![0,1] : Fin 2 → ℂ) w k n - leading (![0,1] : Fin 2 → ℂ) w k n| ≤
        C * (base (![0,1] : Fin 2 → ℂ) w k^n * Real.exp (-γ * n))) ∧
    ¬∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : Fin 2 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      w 0 ≠ w 1 → |exactMass (![0,1] : Fin 2 → ℂ) w k n - leading (![0,1] : Fin 2 → ℂ) w k n| ≤
        C * (base (![0,1] : Fin 2 → ℂ) w k^n * Real.exp (-γ * n)) := by
  have key (T : (Fin 2 → ℝ) → ℕ → ℝ) (hT : ∀ K : ℝ, ∀ᶠ n : ℕ in atTop, ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ w 0 ≠ w 1 ∧ K * base (![0,1] : Fin 2 → ℂ) w k^n <
        |T w n - leading (![0,1] : Fin 2 → ℂ) w k n|) :
      ¬∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : Fin 2 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
        w 0 ≠ w 1 → |T w n - leading (![0,1] : Fin 2 → ℂ) w k n| ≤
          C * (base (![0,1] : Fin 2 → ℂ) w k^n * Real.exp (-γ * n)) := by
    rintro ⟨γ,hγ,C,n₀,h⟩
    obtain ⟨n,⟨w,h1,h2,h3,h4⟩,hn⟩ := ((hT |C|).and (eventually_ge_atTop n₀)).exists
    have h5 := h n hn w h1 h2 h3
    have hb : 0 ≤ base (![0,1] : Fin 2 → ℂ) w k := by
      rw [base_eq]
      exact (pow_nonneg (h1 0).le k).trans (le_max_left _ _)
    have h6 : Real.exp (-γ * n) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ γ * n := by positivity
      linarith
    have h7 : C * (base (![0,1] : Fin 2 → ℂ) w k^n * Real.exp (-γ * n)) ≤
        |C| * base (![0,1] : Fin 2 → ℂ) w k^n := by
      have h8 : 0 ≤ base (![0,1] : Fin 2 → ℂ) w k^n * Real.exp (-γ * n) := by positivity
      refine (mul_le_mul_of_nonneg_right (le_abs_self C) h8).trans ?_
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
      exact mul_le_of_le_one_right (pow_nonneg hb n) h6
    linarith
  constructor
  · apply key (fun w n => tail (![0,1] : Fin 2 → ℂ) w k n)
    intro K
    filter_upwards [error_not_uniform k hk K 1 one_pos] with n h
    obtain ⟨w,h1,h2,h3,_,h5,_⟩ := h
    exact ⟨w,h1,h2,h3,h5⟩
  · apply key (fun w n => exactMass (![0,1] : Fin 2 → ℂ) w k n)
    intro K
    filter_upwards [error_not_uniform k hk K 1 one_pos] with n h
    obtain ⟨w,h1,h2,h3,_,_,h5⟩ := h
    exact ⟨w,h1,h2,h3,h5⟩

end FiniteMath.Verification.LawIntro
