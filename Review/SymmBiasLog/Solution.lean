module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmBiasProof.Log

@[expose] public section

/-! # Failure of log-concavity near the crossing

Paper 11, Section 9.11. Rank is over the rationals. The parameter `hollow` forces zeros on the
diagonal when it is true, the parameter `exactRank` asks for rank exactly `t` when it is true
and for rank at most `t` otherwise. The bounded-torsion Freiman-Ruzsa theorem at one prime is
a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmBiasLog
open Finset
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p`, with exponent `C`: a set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

def rational {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good {n : ℕ} (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

/-- The matrices counted by `N(n, = t)`, `N(n, ≤ t)` and by `N₀`. -/
def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

/-- For either diagonal and either sequence `N_r = N(n, = r)` or `N(n, ≤ r)` there are integers
`r = 4n/5 + o(n)` with `N_(r-1) N_(r+1) / N_r² → ∞`. -/
theorem log_concavity_fails (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf)
    (hollow exactRank : Bool) :
    ∃ r : ℕ → ℕ, Filter.Tendsto (fun n => (r n:ℝ)/n) Filter.atTop (nhds (4/5)) ∧
      Filter.Tendsto (fun n => ((family n (r n - 1) hollow exactRank).card *
        (family n (r n + 1) hollow exactRank).card : ℝ) /
          ((family n (r n) hollow exactRank).card : ℝ)^2) Filter.atTop Filter.atTop := by
  exact FiniteMath.SymmCount.log_concavity_fails p Cf hFR hollow exactRank

end FiniteMath.Verification.SymmBiasLog
