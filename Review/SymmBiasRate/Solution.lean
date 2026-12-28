module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Review.SymmWeightProof.Theorem
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # Biased symmetric Bernoulli matrices

Paper 11, a version of Theorem 8.1. Independent Bernoulli `p` bits are read above the diagonal
and reflected. The diagonal is zero when `hollow` is true, otherwise it consists of further
independent bits. `exactRank` asks for rank exactly `t` when it is true and for rank at most `t`
otherwise. The bounded-torsion Freiman-Ruzsa theorem at one prime is a hypothesis. -/

noncomputable section
namespace FiniteMath.Verification.SymmBiasRate
open Finset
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

/-- Theorem 8.1 with error `O_p(n t ω_t)` in the lower bound on `I_p`. The first part gives
positivity and both bounds for `2 ≤ t ≤ n`, the second the uniform `o(n²)` for `n ≥ t → ∞`,
the third the limiting exponent per `n²` when `t/n → ρ`. -/
theorem biased_rate (ℓ : ℕ) [Fact ℓ.Prime] (C : ℕ) (hFR : FreimanRuzsa ℓ C) (p : ℝ) (p0 : 0 < p)
    (p1 : p < 1) :
    (∃ K : ℝ, ∀ (n t : ℕ) (hollow exactRank : Bool), 2 ≤ t → t ≤ n →
      0 < rankProb p hollow exactRank n t ∧
      unit p * (edges n - lead n t) - K*((n:ℝ)*t*omega t) ≤ cost p hollow exactRank n t ∧
      (p ≤ 1/2 ∨ hollow = false →
        cost p hollow exactRank n t ≤ unit p * (edges n - lead n t) + K*n) ∧
      cost p hollow exactRank n t ≤
        unit p * (edges n - lead n t) + K*(n*√t + (n:ℝ)^2/√t)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t₀ : ℕ, ∀ (n t : ℕ) (hollow exactRank : Bool), t₀ ≤ t → t ≤ n →
      |cost p hollow exactRank n t - unit p * (edges n - lead n t)| ≤ ε*(n:ℝ)^2) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ,
      ∀ (n t : ℕ) (hollow exactRank : Bool), n₀ ≤ n → |(t:ℝ)/n - ρ| ≤ δ →
      |cost p hollow exactRank n t/(n:ℝ)^2 -
        unit p * min ((1-ρ^2)/2) ((1-ρ/2)^2/2)| ≤ ε) := by
  have h := SymmRate.biased_rate ℓ C hFR p0 p1
  simp only [← rankProb_eq] at h
  exact h

/-- The two branches of the limiting exponent meet at `ρ = 4/5`. -/
theorem branches_meet (ρ : ℝ) (h : 0 < ρ) : (1-ρ^2)/2 = (1-ρ/2)^2/2 ↔ ρ = 4/5 := by
  exact SymmRate.rate_meet h

end FiniteMath.Verification.SymmBiasRate
