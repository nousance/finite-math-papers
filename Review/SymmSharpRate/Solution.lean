module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Review.SymmSharpProof.Rate

@[expose] public section

/-! # Sharp rates for symmetric binary matrices

The order n and rank t vary independently subject to 2 ≤ t ≤ n.
Both statements assume the bounded-torsion Freiman–Ruzsa theorem at
one prime. The parameter `hollow` forces a zero diagonal and
`exactRank` chooses equality instead of an upper bound.
-/

noncomputable section
namespace FiniteMath.Verification.SymmSharpRate
open Finset
open scoped Classical Pointwise

/-- The bounded-torsion Freiman-Ruzsa theorem of Gowers, Green, Manners and Tao at the
prime `p` with exponent `C`. A set of doubling `M` in a finite vector space over the field
of order `p` lies in at most `(2M)^C` translates of a subspace no larger than the set. -/
def FreimanRuzsa (p C : ℕ) : Prop :=
  ∀ (d : ℕ) (A : Finset (Fin d → ZMod p)) (M : ℝ), A.Nonempty →
    ((A + A).card : ℝ) ≤ M * A.card →
    ∃ (H : Submodule (ZMod p) (Fin d → ZMod p)) (T : Finset (Fin d → ZMod p)),
      (T.card : ℝ) ≤ (2*M)^C ∧ Nat.card H ≤ A.card ∧ ∀ a ∈ A, ∃ t ∈ T, a - t ∈ H

/-- `T_s = log₂ (s+2)`. -/
def bigT (s : ℝ) : ℝ := Real.logb 2 (s+2)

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

/-- `M = n(n-1)/2`, the number of entries above the diagonal. -/
def edges (n : ℝ) : ℝ := n*(n-1)/2

/-- The probability of an event for independent bits at all positions, one with probability `p`.
Only the bits on and above the diagonal are read below. -/
def prob {n : ℕ} (p : ℝ) (S : (Fin n → Fin n → Bool) → Prop) : ℝ :=
  ∑ ω ∈ univ.filter S, ∏ i, ∏ j, if ω i j then p else 1 - p

/-- The symmetric 0/1 matrix read from the bits on and above the diagonal, with zero diagonal
when `hollow` is true. -/
def table {n : ℕ} (hollow : Bool) (ω : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i < j then (if ω i j then 1 else 0) else if j < i then
    (if ω j i then 1 else 0) else if hollow then 0 else if ω i i then 1 else 0

/-- The probability that the rank is `t`, or at most `t`. -/
def rankProb (p : ℝ) (hollow exactRank : Bool) (n t : ℕ) : ℝ :=
  prob p fun ω : Fin n → Fin n → Bool =>
    if exactRank then (table hollow ω).rank = t else (table hollow ω).rank ≤ t

/-- `I_p(n,t)`, the negative logarithm of that probability. -/
def cost (p : ℝ) (hollow exactRank : Bool) (n t : ℕ) : ℝ :=
  -Real.logb 2 (rankProb p hollow exactRank n t)

/-- `log₂ (1/q)` with `q = max(p, 1-p)`. -/
def unit (p : ℝ) : ℝ := Real.logb 2 (1 / max p (1-p))

theorem table_eq {n : ℕ} (hollow : Bool) (ω : Fin n → Fin n → Bool) :
    table hollow ω = SymmBias.mat (SymmRate.ent hollow) n ω := by
  ext i j
  simp only [table, SymmBias.mat, Matrix.of_apply, SymmRate.ent]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.le, Fin.val_ne_of_ne h.ne]
  · cases hollow <;> simp
  · simp [h, h.not_gt, h.not_ge, Fin.val_ne_of_ne h.ne]

theorem prob_eq {n : ℕ} (p : ℝ) (S : (Fin n → Fin n → Bool) → Prop) :
    prob p S = SymmBias.ex (SymmRate.bern p) n fun ω => SymmBias.ind (S ω) :=
  SymmRate.prob_ex (SymmRate.bern p) S

theorem rankProb_eq (p : ℝ) (hollow exactRank : Bool) (n t : ℕ) :
    rankProb p hollow exactRank n t = SymmRate.rankP p hollow exactRank n t := by
  unfold rankProb SymmRate.rankP
  rw [prob_eq]
  simp only [table_eq]

/-- The binary count in bits with error of order n t / T_t. -/
theorem binary_count (ℓ : ℕ) [Fact ℓ.Prime] (C : ℕ) (hFR : FreimanRuzsa ℓ C) :
    ∃ K : ℝ, ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      |Real.logb 2 (family n t hollow exactRank).card - lead n t| ≤ K*((n:ℝ)*t/bigT t) := by
  exact SymmWeight.Sharp.binary_count ℓ C hFR

/-- The lower error in the negative log probability is of order n t / T_t.
The reverse error is linear when p ≤ 1/2 or the diagonal is free. -/
theorem biased_rate (ℓ : ℕ) [Fact ℓ.Prime] (C : ℕ) (hFR : FreimanRuzsa ℓ C)
    (p : ℝ) (p0 : 0 < p) (p1 : p < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      0 < rankProb p hollow exactRank n t ∧
      unit p * (edges n - lead n t) - K*((n:ℝ)*t/bigT t) ≤ cost p hollow exactRank n t ∧
      (p ≤ 1/2 ∨ hollow = false →
        cost p hollow exactRank n t ≤ unit p * (edges n - lead n t) + K*n) ∧
      cost p hollow exactRank n t ≤
        unit p * (edges n - lead n t) + K*(n*√t + (n:ℝ)^2/√t) := by
  have h := SymmWeight.Sharp.biased_rate ℓ C hFR p p0 p1
  simp only [← rankProb_eq] at h
  exact h

end FiniteMath.Verification.SymmSharpRate
