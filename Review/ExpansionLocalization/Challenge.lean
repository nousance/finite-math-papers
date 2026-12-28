module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification

open Filter Finset
open scoped Classical Topology

namespace DeficitLocalization

def entries {m l : ℕ} (x : Fin l → Fin m → Fin 3) : Matrix (Fin m) (Fin l) ℝ :=
  (Matrix.of fun i j => ![(0 : ℤ),1,-1] (x j i)).map (Int.castRingHom ℝ)

/-- The rank is at most t, yet every set of at most a s complete rows
has defect less than a and every set of at most b s complete columns
has defect less than b. -/
def unwitnessed {m l : ℕ} (t a b s : ℕ) (A : Matrix (Fin m) (Fin l) ℝ) : Prop :=
  A.rank ≤ t ∧
    (∀ I : Finset (Fin m), I.card ≤ a*s →
      I.card < (A.submatrix (fun i : ↥I => i.val) id).rank + a) ∧
    (∀ J : Finset (Fin l), J.card ≤ b*s →
      J.card < (A.submatrix id (fun j : ↥J => j.val)).rank + b)

/-- Probability of missing both bounded witnesses in an iid ternary matrix. -/
def exceptionMass (t a b s : ℕ) (ρ δ : ℝ) : ℝ :=
  ∑ x : Fin (t+b) → Fin (t+a) → Fin 3,
    if unwitnessed t a b s (entries x)
    then ∏ j, ∏ i, ![ρ, (1-ρ)*(1/2+δ), (1-ρ)*(1/2-δ)] (x j i)
    else 0

end DeficitLocalization

open DeficitLocalization

/-- Lemma 9. Except for a strict exponential error, rank at most t
forces a bounded set of rows or columns realizing the full deficit.
The same size cutoff and rate work throughout a positive density window. -/
theorem localization_gap :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ T : ℝ, 0 ≤ T →
    ∃ s : ℕ, ∃ c w : ℝ, 2 ≤ s ∧ 0 < c ∧ c < (1/2 : ℝ)^(a+b-1) ∧ 0 < w ∧
    ∀ᶠ t : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (t : ℝ)*δ^2 ≤ T →
      exceptionMass t a b s ρ δ ≤ c^t := by
  sorry

/-- For any slack factor R above one, the coarser square estimate alone
suffices along every sequence of laws with vanishing zero probability
and bounded bias budget. -/
theorem localization_relaxed :
    ∀ R : ℝ, 1 < R → ∀ a b : ℕ, 0 < a → 0 < b → ∀ T : ℝ, 0 ≤ T →
    ∀ ρ δ : ℕ → ℝ, (∀ᶠ t in atTop, 0 ≤ ρ t) → Tendsto ρ atTop (𝓝 0) →
    (∀ᶠ t : ℕ in atTop, (t : ℝ)*(δ t)^2 ≤ T) →
    ∃ s : ℕ, ∃ c : ℝ, 2 ≤ s ∧ 0 < c ∧ c < R*(1/2 : ℝ)^(a+b-1) ∧
      ∀ᶠ t : ℕ in atTop, exceptionMass t a b s (ρ t) (δ t) ≤ c^t := by
  sorry

/-- A short dependent row set supplies a pivot. Delete it and reduce a
by one while preserving the absence of bounded witnesses. A single table
recovers every entry of the deleted row from at most s other entries of
its column. A label equal to the deleted index supplies a constant zero. -/
theorem localization_pivot :
    ∀ m l t a b s : ℕ, 0 < a → ∀ x : Fin l → Fin (m+1) → Fin 3,
      unwitnessed t a b s (entries x) →
      (∃ I : Finset (Fin (m+1)), I.card ≤ s ∧
        ((entries x).submatrix (fun i : ↥I => i.val) id).rank < I.card) →
      2 ≤ a ∧ ∃ (i : Fin (m+1)) (w : Fin s → Fin (m+1)) (f : (Fin s → Fin 3) → Fin 3),
        unwitnessed t (a-1) b s ((entries x).submatrix i.succAbove id) ∧
        ∀ j : Fin l, x j i = f (fun k => if w k = i then 0 else x j (w k)) := by
  sorry

end FiniteMath.Boundary.Verification
end
