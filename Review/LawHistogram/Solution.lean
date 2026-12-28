module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Review.LawExtraProof.HistClose

@[expose] public section

/-! Paper 2, the corollary of the section "Conditioning on a prescribed histogram". The law has the distinct
letters `a x` with positive probabilities `w x`. The proof file does not import the statement
file. The statements were prepared by the same project as the proofs. -/

noncomputable section
namespace FiniteMath.Verification.LawHistogram
open Finset Filter Matrix
open scoped Classical Topology

variable {n : ℕ} {ι : Type} [Fintype ι] {F : Type*} [Field F]

/-- How many entries of the matrix are the letter `x`. -/
def count (X : Matrix (Fin n) (Fin n) ι) (x : ι) : ℕ := #{p : Fin n × Fin n | X p.1 p.2 = x}

/-- The probability of an event for a matrix chosen uniformly among those with exactly `N x` entries `x`,
for every letter `x`. -/
def prescribed (N : ι → ℕ) (E : Matrix (Fin n) (Fin n) ι → Prop) : ℝ :=
  (#{X : Matrix (Fin n) (Fin n) ι | (∀ x, count X x = N x) ∧ E X} : ℝ) /
    #{X : Matrix (Fin n) (Fin n) ι | ∀ x, count X x = N x}

/-- The numbers `z x` with `N x = n² w x + n z x`. -/
def deviation (w : ι → ℝ) (n : ℕ) (N : ι → ℕ) (x : ι) : ℝ := (N x - (n : ℝ) ^ 2 * w x) / n

/-- Counts with sum `n²` whose deviations are at most `B`. -/
def Allowed (w : ι → ℝ) (B : ℝ) (n : ℕ) (N : ι → ℕ) : Prop :=
  ∑ x, N x = n ^ 2 ∧ ∀ x, |deviation w n N x| ≤ B

def normSq (w u : ι → ℝ) : ℝ := ∑ x, u x ^ 2 / w x

/-- The factor `R(b)` for the deviations `z`. -/
def factor (w z b : ι → ℝ) : ℝ := Real.exp ((normSq w z - normSq w fun x => z x - b x) / 2)

/-- The probability of zero. -/
def zeroMass (a : ι → F) (w : ι → ℝ) : ℝ := ∑ x, if a x = 0 then w x else 0

/-- The unit mass on zero. -/
def zeroUnit (a : ι → F) (x : ι) : ℝ := if a x = 0 then 1 else 0

/-- The law of the common letter of `k+1` independent equal letters. -/
def common (w : ι → ℝ) (k : ℕ) (x : ι) : ℝ := w x ^ (k + 1) / ∑ y, w y ^ (k + 1)

/-- Multiplication by the nonzero scalar `t` preserves the law. -/
def lawMultiplier (a : ι → F) (w : ι → ℝ) (t : F) : Prop :=
  t ≠ 0 ∧ ∃ σ : ι ≃ ι, (∀ x, w (σ x) = w x) ∧ ∀ x, a (σ x) = t * a x

/-- The larger of the two exponential bases. -/
def base (a : ι → F) (w : ι → ℝ) (k : ℕ) : ℝ := max (zeroMass a w ^ k) (∑ x, w x ^ (k + 1))

/-- The two leading terms. The first one vanishes when zero is not a letter. -/
def leading (a : ι → F) (w : ι → ℝ) (k n : ℕ) (z : ι → ℝ) : ℝ :=
  2 * (n.choose k : ℝ) * zeroMass a w ^ (n * k) * factor w z (fun x => k * (zeroUnit a x - w x)) +
    2 * (Set.ncard {t | lawMultiplier a w t} : ℝ) ^ k * (n.choose (k + 1) : ℝ) *
      (∑ x, w x ^ (k + 1)) ^ n * factor w z (fun x => (k + 1) * (common w k x - w x))

/-- The other statements are not empty: for large `n` some counts have deviations at most one. -/
theorem allowed_exists (w : ι → ℝ) (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) :
    ∀ᶠ n : ℕ in atTop, ∃ N, Allowed w 1 n N := by
  exact FiniteMath.LawHistogram.near_exists hw hs

/-- For every law with at least two letters, the probabilities of corank at least `k` and of corank exactly
`k` have the same exponential rate as for independent entries, uniformly for bounded deviations. -/
theorem prescribed_rate [Algebra ℚ F] [Nontrivial ι] (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (k : ℕ) (hk : 0 < k)
    (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Allowed w B n N →
      (0 < prescribed N (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k ≤ n) ∧
        |Real.log (prescribed N fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k ≤ n) / n -
          Real.log (base a w k)| < ε) ∧
      (0 < prescribed N (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k = n) ∧
        |Real.log (prescribed N fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k = n) / n -
          Real.log (base a w k)| < ε) := by
  exact FiniteMath.LawHistogram.prescribed_rate ha hw hs hk B hε

/-- For a nonuniform law, both probabilities are asymptotic to the two leading terms, uniformly for bounded
deviations. -/
theorem prescribed_asymptotics [Algebra ℚ F] (a : ι → F) (ha : Function.Injective a)
    (w : ι → ℝ) (hw : ∀ x, 0 < w x) (hs : ∑ x, w x = 1) (hn : ∃ x y, w x ≠ w y)
    (k : ℕ) (hk : 0 < k) (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N, Allowed w B n N →
      0 < leading a w k n (deviation w n N) ∧
      |prescribed N (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k ≤ n) -
        leading a w k n (deviation w n N)| ≤ ε * leading a w k n (deviation w n N) ∧
      |prescribed N (fun X : Matrix (Fin n) (Fin n) ι => (X.map a).rank + k = n) -
        leading a w k n (deviation w n N)| ≤ ε * leading a w k n (deviation w n N) := by
  exact FiniteMath.LawHistogram.leading_asymptotics ha hw hs hn hk B hε

end FiniteMath.Verification.LawHistogram
