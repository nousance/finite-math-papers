module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.LiminfLimsup
public import Review.ExpansionSecondProof.Bridge

@[expose] public section

/-!
# The denominator of a rectangular random matrix

Theorem "denominator bound" of The second term in the singularity probability of a random
sign matrix. The entries are independent with values 0, +1 and −1 of masses ρ,
(1−ρ)(1/2+δ) and (1−ρ)(1/2−δ).
-/

noncomputable section
namespace FiniteMath.Verification.ExpansionDenominator

open Filter Finset Matrix Topology
open scoped Classical

variable {m N : ℕ}

/-- The values of the three letters. -/
def letter : Fin 3 → ℤ := ![0, 1, -1]

/-- The masses of the three letters. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)]

/-- The m by N integer matrix with the listed columns. -/
def matrix (X : Fin N → Fin m → Fin 3) : Matrix (Fin m) (Fin N) ℤ :=
  of fun i j => letter (X j i)

/-- The probability of an event on m by N matrices with independent entries. -/
def probability (m N : ℕ) (ρ δ : ℝ) (E : (Fin N → Fin m → Fin 3) → Prop) : ℝ :=
  ∑ X, if E X then ∏ j, ∏ i, entry ρ δ (X j i) else 0

/-- The rank over the real numbers. -/
def realRank (X : Fin N → Fin m → Fin 3) : ℕ := ((matrix X).map ((↑) : ℤ → ℝ)).rank

/-- The least positive integer h for which every h e_i is an integer combination of the
columns of A. -/
def denominator (A : Matrix (Fin m) (Fin N) ℤ) : ℕ :=
  sInf {h : ℕ | 0 < h ∧ ∀ i : Fin m, ∃ u : Fin N → ℤ, A *ᵥ u = Pi.single i (h : ℤ)}

/-- The upper exponential base of a sequence. -/
def upperBase (a : ℕ → ℝ) : ℝ := limsup (fun n => a n ^ (1 / (n : ℝ))) atTop

/-- The constant C = log(4/3) + 10⁻¹¹. -/
def cost : ℝ := Real.log (4/3) + 1/10^11

/-- Full row rank and a denominator of at least exp(0.66 m). -/
def Large (X : Fin (m+1) → Fin m → Fin 3) : Prop :=
  realRank X = m ∧ Real.exp (0.66 * m) ≤ denominator (matrix X)

/-- The denominator bound. The law has index n(m) = m + O(1). -/
theorem denominator_bound {ρ δ : ℕ → ℝ} {T : ℝ} (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₁ : ∀ n, ρ n ≤ 1)
    (hδ₁ : ∀ n, |δ n| ≤ 1/2) (hρ : Tendsto ρ atTop (𝓝 0))
    (hδ : ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T) (n : ℕ → ℕ) (J : ℕ) (hn : ∀ m, m ≤ n m + J)
    (_hn' : ∀ m, n m ≤ m + J) :
    upperBase (fun m => probability m (m+1) (ρ (n m)) (δ (n m)) Large) ≤ Real.exp (-cost) := by
  exact FiniteMath.SecondTerm.denominator_base hρ₀ hρ₁ hδ₁ hρ hδ n J hn

/-- The base on the right is below 3/4. -/
theorem base_lt : Real.exp (-cost) < 3/4 := by
  unfold cost
  have h : -(Real.log (4/3) + 1/10^11) = Real.log (3/4) + -(1/10^11) := by
    have : Real.log (3/4) = -Real.log (4/3) := by rw [← Real.log_inv]; norm_num
    rw [this]; ring
  rw [h, Real.exp_add, Real.exp_log (by norm_num)]
  have : Real.exp (-(1/10^11)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- The bound is uniform over a window of laws. -/
theorem denominator_uniform {η : ℝ} (hη : 0 < η) :
    ∃ w > 0, ∀ᶠ m : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → |δ| ≤ w →
      probability m (m+1) ρ δ Large ≤ Real.exp (-((cost - η) * m)) := by
  exact FiniteMath.SecondTerm.denominator_window hη

end FiniteMath.Verification.ExpansionDenominator
end
