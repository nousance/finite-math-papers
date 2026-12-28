module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmCatalogueProof.Theorem

@[expose] public section

/-! # The number of symmetric binary matrices of low rank

Paper 11, a weaker form of Theorem 1.1. Rank is over the rationals. The parameter `hollow`
forces zeros on the diagonal when it is true, the parameter `exactRank` asks for rank exactly
`t` when it is true and for rank at most `t` otherwise. The bounded-torsion Freiman-Ruzsa
theorem at one prime is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmCountMain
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

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℝ) : ℝ := Real.logb 2 (s+2)

/-- `ω_s = sqrt (log₂ (2 T_s) / T_s)`. -/
def omega (s : ℝ) : ℝ := Real.sqrt (Real.logb 2 (2 * bigT s) / bigT s)

/-- The leading term `F(n,t) = max (t²/2, nt/2 - t²/8)`. -/
def lead (n t : ℝ) : ℝ := max (t^2/2) (n*t/2 - t^2/8)

abbrev Board (n : ℕ) := Fin n → Fin n → Bool

def rational {n : ℕ} (X : Board n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if X i j then 1 else 0

def Good {n : ℕ} (X : Board n) (hollow : Bool) : Prop :=
  (∀ i j, X i j = X j i) ∧ (hollow = true → ∀ i, X i i = false)

/-- The matrices counted by `N(n, = t)`, `N(n, ≤ t)` and by `N₀`. -/
def family (n t : ℕ) (hollow exactRank : Bool) : Finset (Board n) :=
  univ.filter fun X => Good X hollow ∧
    if exactRank then (rational X).rank = t else (rational X).rank ≤ t

/-- In this version of Theorem 1.1 the error is `O(n t ω_t)` uniformly for `2 ≤ t ≤ n`, hence
`o(n t)` uniformly for `n ≥ t → ∞`, and `o(n²)` uniformly for `0 ≤ t ≤ n` for cumulative rank. -/
theorem binary_count (p : ℕ) [Fact p.Prime] (Cf : ℕ) (hFR : FreimanRuzsa p Cf) :
    (∃ K : ℝ, ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ K*((n:ℝ)*t*omega t)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ (n t : ℕ) (hollow exactRank : Bool), t₀ ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ ε*((n:ℝ)*t)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n t : ℕ) (hollow : Bool), n₀ ≤ n → t ≤ n →
      |Real.logb 2 (family n t hollow false).card - lead n t| ≤ ε*(n:ℝ)^2) := by
  exact FiniteMath.SymmCount.count_theorem p Cf hFR

/-- The two positive-rank branches meet at `t = 4n/5`. -/
theorem branches_meet (n t : ℝ) (ht : 0 < t) : t^2/2 = n*t/2 - t^2/8 ↔ t = 4*n/5 := by
  exact FiniteMath.SymmCount.branches_meet ht

end FiniteMath.Verification.SymmCountMain
