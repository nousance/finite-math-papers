module

public import Review.SymmGridProof.Laws
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

@[expose] public section

/-! # Independent entries from a fixed pool with bounded atoms

Paper 11, Section 9.2, the example after Proposition 9.1. The bounded-torsion Freiman-Ruzsa theorem
at one prime is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmGridLaws
open Finset Matrix MeasureTheory ProbabilityTheory
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `ℓ`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `ℓ` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (ℓ C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod ℓ)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod ℓ) (Fin d → ZMod ℓ)) (T : Finset (Fin d → ZMod ℓ)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℝ) : ℝ := Real.logb 2 (s+2)

/-- `ω_s = sqrt (log₂ (2 T_s) / T_s)`. -/
def omega (s : ℝ) : ℝ := Real.sqrt (Real.logb 2 (2 * bigT s) / bigT s)

/-- The leading term `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

/-- The complex matrices with `Aᵀ = εA` (ordinary transpose), with the entry at each strict upper
position `(i,j)` in its own set `A i j` and the diagonal entry at `i` in the set `D i`. For `ε = -1`
the transpose rule makes the diagonal zero. -/
def Admissible {n : ℕ} (ε : ℂ) (A : Fin n → Fin n → Finset ℂ) (D : Fin n → Finset ℂ) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  {M | Mᵀ = ε • M ∧ (∀ i j, i < j → M i j ∈ A i j) ∧ ∀ i, M i i ∈ D i}

/-- The example after Proposition 9.1. The strict upper entries of a random matrix with `Aᵀ = εA` are
independent with values in a fixed pool, not necessarily with the same law, and no value has
probability more than `q < 1`. The diagonal entries take values in sets from the pool enlarged by
zero and may depend on the other entries. Then the rank is at most `t` with probability at most
`q^(M - F(n,t) - K n t ω_t)`, where `M = n(n-1)/2`, uniformly for `q` in `[q₁, q₂]` inside `(0,1)`. -/
theorem independent_entries (ℓ : ℕ) [Fact ℓ.Prime] (C : ℕ) (hFR : FreimanRuzsa ℓ C) (P : Finset ℂ)
    (q₁ q₂ : ℝ) (h₁ : 0 < q₁) (h₂ : q₂ < 1) :
    ∃ K : ℝ, ∀ q : ℝ, q₁ ≤ q → q ≤ q₂ → ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∀ (n t : ℕ) (D : Fin n → Finset ℂ),
      (∀ i, D i ⊆ insert 0 P) → 2 ≤ t → t ≤ n →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Matrix (Fin n) (Fin n) ℂ),
      (∀ ω, X ω ∈ Admissible ε (fun _ _ => P) D) →
      (∀ i j, i < j → Measurable fun ω => X ω i j) →
      iIndepFun (fun (e : {e : Fin n × Fin n // e.1 < e.2}) ω => X ω e.1.1 e.1.2) μ →
      (∀ i j, i < j → ∀ x, μ.real {ω | X ω i j = x} ≤ q) →
      μ.real {ω | (X ω).rank ≤ t} ≤ q^((n:ℝ)*(n-1)/2 - lead n t - K*((n:ℝ)*t*omega t)) := by
  exact SymmGrid.independent_entries ℓ C hFR P q₁ q₂ h₁ h₂

end FiniteMath.Verification.SymmGridLaws
