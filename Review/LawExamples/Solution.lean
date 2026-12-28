module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Review.LawMoreProof.Shifts

@[expose] public section

/-! Paper 2, the sections "Fixed unequal sign probabilities" and "Zero versus coincidence". The rank is taken
over the complex numbers. The proof file does not import the statement file. The statements were prepared by the
same project as the proofs. -/

noncomputable section
namespace FiniteMath.Verification.LawExamples
open Finset Filter Matrix
open scoped Classical Topology

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- The probability of an event for an `n` by `n` matrix with independent entries, each of which is the letter
`a x` with probability `w x`. -/
def prob (a : ι → ℂ) (w : ι → ℝ) (E : Matrix (Fin n) (Fin n) ℂ → Prop) : ℝ :=
  ∑ X : Matrix (Fin n) (Fin n) ι, if E (X.map a) then ∏ i, ∏ j, w (X i j) else 0

/-- The matrix has rank at most `n-k`. -/
def atLeast (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop := M.rank + k ≤ n

/-- The matrix has rank exactly `n-k`. -/
def exactly (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop := M.rank + k = n

/-- The probability of the complex number `y` under the law. -/
def mass (a : ι → ℂ) (w : ι → ℝ) (y : ℂ) : ℝ := ∑ x, if a x = y then w x else 0

/-- The nonzero scalars that preserve the law under multiplication. -/
def symmetries (a : ι → ℂ) (w : ι → ℝ) : Set ℂ := {t | t ≠ 0 ∧ ∀ y, mass a w (t * y) = mass a w y}

/-! ## Unequal signs -/

/-- The letters `1` and `-1`. -/
def sign (b : Bool) : ℂ := if b then 1 else -1

/-- The first letter has probability `p`, the second `1-p`. -/
def two (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The number `c`, the probability that `k+1` independent letters agree. -/
def agree (p : ℝ) (k : ℕ) : ℝ := p ^ (k + 1) + (1 - p) ^ (k + 1)

/-- The probability of an event for a matrix chosen uniformly among the sign matrices with exactly `N`
positive entries. -/
def prescribed (N : ℕ) (E : Matrix (Fin n) (Fin n) ℂ → Prop) : ℝ :=
  (#{X : Matrix (Fin n) (Fin n) Bool | #{c : Fin n × Fin n | X c.1 c.2 = true} = N ∧ E (X.map sign)} : ℝ) /
    #{X : Matrix (Fin n) (Fin n) Bool | #{c : Fin n × Fin n | X c.1 c.2 = true} = N}

/-- The factor for a prescribed count of positive entries. -/
def factor (p : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-((k + 1 : ℝ) ^ 2 * (p - p ^ (k + 1) / agree p k) ^ 2) / (2 * p * (1 - p)))

/-- Only the scalar one preserves a law of unequal signs. -/
theorem sign_symmetries (p : ℝ) (hp : 0 < p) (hp' : p < 1) (h : p ≠ 1 / 2) :
    symmetries sign (two p) = {1} := by
  exact FiniteMath.LawExamples.sign_symmetries hp h

/-- The leading term for unequal signs, for the tail and for exact corank. -/
theorem sign_asymptotics (p : ℝ) (hp : 0 < p) (hp' : p < 1) (h : p ≠ 1 / 2) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => prob (n := n) sign (two p) (atLeast k) /
      ((n.choose (k + 1) : ℝ) * agree p k ^ n)) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => prob (n := n) sign (two p) (exactly k) /
      ((n.choose (k + 1) : ℝ) * agree p k ^ n)) atTop (𝓝 2) := by
  exact FiniteMath.LawExamples.sign_asymptotics hp hp' h hk

/-- The count of positive entries is prescribed and differs from `n²p` by at most `B`. The probability divided
by the one for independent entries tends to the factor, uniformly for all such counts. -/
theorem prescribed_ratio (p : ℝ) (hp : 0 < p) (hp' : p < 1) (h : p ≠ 1 / 2) (k : ℕ) (hk : 0 < k)
    (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, |(N : ℝ) - (n : ℝ) ^ 2 * p| ≤ B →
      |prescribed (n := n) N (atLeast k) / prob (n := n) sign (two p) (atLeast k) - factor p k| < ε ∧
      |prescribed (n := n) N (exactly k) / prob (n := n) sign (two p) (exactly k) - factor p k| < ε := by
  exact FiniteMath.LawExamples.prescribed_ratio hp hp' h hk B hε

/-- The exponential base is the one for independent entries. -/
theorem prescribed_rate (p : ℝ) (hp : 0 < p) (hp' : p < 1) (k : ℕ) (hk : 0 < k)
    (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, |(N : ℝ) - (n : ℝ) ^ 2 * p| ≤ B →
      |Real.log (prescribed (n := n) N (atLeast k)) / n - Real.log (agree p k)| < ε ∧
      |Real.log (prescribed (n := n) N (exactly k)) / n - Real.log (agree p k)| < ε := by
  exact FiniteMath.LawExamples.prescribed_rate hp hp' hk B hε

/-- The factor changes the multiplier: it lies strictly between zero and one. -/
theorem factor_range (p : ℝ) (hp : 0 < p) (hp' : p < 1) (h : p ≠ 1 / 2) (k : ℕ) (hk : 0 < k) :
    0 < factor p k ∧ factor p k < 1 := by
  exact FiniteMath.LawExamples.factor_range hp hp' h hk

theorem factor_example : factor (1 / 4) 1 = Real.exp (-(24 / 100)) := by
  exact FiniteMath.LawExamples.factor_example

/-! ## Zero lines and proportional lines -/

/-- There are `k` zero rows. -/
def zeroRows (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ S : Finset (Fin n), #S = k ∧ ∀ i ∈ S, ∀ j, M i j = 0

/-- There are `k+1` rows, any two of which agree up to a factor in `G`. -/
def copies (G : Set ℂ) (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ S : Finset (Fin n), #S = k + 1 ∧ ∀ i ∈ S, ∀ i' ∈ S, ∃ g ∈ G, ∀ j, M i j = g * M i' j

/-- The share of the matrices of corank at least `k` that have `k` zero rows or `k` zero columns. -/
def zeroShare (a : ι → ℂ) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  prob (n := n) a w (fun M => atLeast k M ∧ (zeroRows k M ∨ zeroRows k Mᵀ)) / prob (n := n) a w (atLeast k)

/-- The share of the matrices of corank at least `k` in which `k+1` rows, or `k+1` columns, agree up to
factors in `G`. -/
def copyShare (G : Set ℂ) (a : ι → ℂ) (w : ι → ℝ) (k n : ℕ) : ℝ :=
  prob (n := n) a w (fun M => atLeast k M ∧ (copies G k M ∨ copies G k Mᵀ)) / prob (n := n) a w (atLeast k)

/-! ## The letters zero and one -/

/-- The letters `0` and `1`. With the law `two a` zero has probability `a`. -/
def bit (b : Bool) : ℂ := if b then 0 else 1

/-- The two bases change their order at `1/2`. -/
theorem bit_bases (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ) (hk : 0 < k) :
    (agree a k < a ^ k ↔ 1 / 2 < a) ∧ (a ^ k < agree a k ↔ a < 1 / 2) := by
  exact FiniteMath.LawExamples.bit_bases ha ha' hk

/-- The exponential rate of the tail and of exact corank. -/
theorem bit_rate (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.log (prob (n := n) bit (two a) (atLeast k)) / n) atTop
      (𝓝 (Real.log (if 1 / 2 < a then a ^ k else agree a k))) ∧
    Tendsto (fun n : ℕ => Real.log (prob (n := n) bit (two a) (exactly k)) / n) atTop
      (𝓝 (Real.log (if 1 / 2 < a then a ^ k else agree a k))) := by
  exact FiniteMath.LawExamples.bit_rate ha ha' hk

/-- The leading term counts zero lines above `1/2`, and equal lines below. -/
theorem bit_leading (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ) (hk : 0 < k) :
    (1 / 2 < a →
      Tendsto (fun n : ℕ => prob (n := n) bit (two a) (atLeast k) /
        (2 * (n.choose k : ℝ) * a ^ (k * n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => prob (n := n) bit (two a) (exactly k) /
        (2 * (n.choose k : ℝ) * a ^ (k * n))) atTop (𝓝 1)) ∧
    (a < 1 / 2 →
      Tendsto (fun n : ℕ => prob (n := n) bit (two a) (atLeast k) /
        (2 * (n.choose (k + 1) : ℝ) * agree a k ^ n)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => prob (n := n) bit (two a) (exactly k) /
        (2 * (n.choose (k + 1) : ℝ) * agree a k ^ n)) atTop (𝓝 1)) := by
  exact FiniteMath.LawExamples.bit_leading ha ha' hk

/-- Almost all matrices of corank at least `k` have `k` zero rows or columns if `a > 1/2`. For `a ≤ 1/2`
almost none has. -/
theorem bit_zero_share (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ) (hk : 0 < k) :
    (1 / 2 < a → Tendsto (zeroShare bit (two a) k) atTop (𝓝 1)) ∧
    (a ≤ 1 / 2 → Tendsto (zeroShare bit (two a) k) atTop (𝓝 0)) := by
  exact FiniteMath.LawExamples.bit_zero_share ha ha' hk

/-- Almost all have `k+1` equal rows or columns if `a < 1/2`. For `a > 1/2` almost none has. -/
theorem bit_copy_share (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ) (hk : 0 < k) :
    (a < 1 / 2 → Tendsto (copyShare {1} bit (two a) k) atTop (𝓝 1)) ∧
    (1 / 2 < a → Tendsto (copyShare {1} bit (two a) k) atTop (𝓝 0)) := by
  exact FiniteMath.LawExamples.bit_copy_share ha ha' hk

/-! ## The letters minus one, zero and one -/

/-- The letters `-1`, `0` and `1`. -/
def trit : Fin 3 → ℂ := ![-1, 0, 1]

/-- Zero has probability `a`, and the other two letters are equally likely. -/
def three (a : ℝ) : Fin 3 → ℝ := ![(1 - a) / 2, a, (1 - a) / 2]

/-- The base of the proportional lines. -/
def base (a : ℝ) (k : ℕ) : ℝ := a ^ (k + 1) + (1 / 2) ^ k * (1 - a) ^ (k + 1)

/-- The base is the probability that `k+1` independent letters agree. -/
theorem base_eq (a : ℝ) (k : ℕ) : base a k = ∑ x, three a x ^ (k + 1) := by
  exact FiniteMath.LawExamples.base_eq a k

/-- The two bases change their order at `1/3`. -/
theorem trit_bases (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ) (hk : 0 < k) :
    (base a k < a ^ k ↔ 1 / 3 < a) ∧ (a ^ k < base a k ↔ a < 1 / 3) := by
  exact FiniteMath.LawExamples.trit_bases ha ha' hk

/-- Two scalars preserve the law, so the `k` lines of a proportional block other than its anchor have `2^k`
allowed sign patterns. -/
theorem sign_patterns (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ) :
    symmetries trit (three a) = {1, -1} ∧
      Set.ncard {g : Fin k → ℂ | ∀ i, g i ∈ symmetries trit (three a)} = 2 ^ k := by
  exact FiniteMath.LawExamples.sign_patterns ha' k

theorem trit_rate (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.log (prob (n := n) trit (three a) (atLeast k)) / n) atTop
      (𝓝 (Real.log (if 1 / 3 < a then a ^ k else base a k))) ∧
    Tendsto (fun n : ℕ => Real.log (prob (n := n) trit (three a) (exactly k)) / n) atTop
      (𝓝 (Real.log (if 1 / 3 < a then a ^ k else base a k))) := by
  exact FiniteMath.LawExamples.trit_rate ha ha' hk

/-- The leading term counts zero lines above `1/3`, and below it proportional blocks with their `2^k` sign
patterns. -/
theorem trit_leading (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ) (hk : 0 < k) :
    (1 / 3 < a →
      Tendsto (fun n : ℕ => prob (n := n) trit (three a) (atLeast k) /
        (2 * (n.choose k : ℝ) * a ^ (k * n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => prob (n := n) trit (three a) (exactly k) /
        (2 * (n.choose k : ℝ) * a ^ (k * n))) atTop (𝓝 1)) ∧
    (a < 1 / 3 →
      Tendsto (fun n : ℕ => prob (n := n) trit (three a) (atLeast k) /
        (2 * 2 ^ k * (n.choose (k + 1) : ℝ) * base a k ^ n)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => prob (n := n) trit (three a) (exactly k) /
        (2 * 2 ^ k * (n.choose (k + 1) : ℝ) * base a k ^ n)) atTop (𝓝 1)) := by
  exact FiniteMath.LawExamples.trit_leading ha ha' hk

/-- Almost all matrices of corank at least `k` have `k` zero rows or columns if `a > 1/3`. For `a ≤ 1/3`
almost none has. -/
theorem trit_zero_share (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ) (hk : 0 < k) :
    (1 / 3 < a → Tendsto (zeroShare trit (three a) k) atTop (𝓝 1)) ∧
    (a ≤ 1 / 3 → Tendsto (zeroShare trit (three a) k) atTop (𝓝 0)) := by
  exact FiniteMath.LawExamples.trit_zero_share ha ha' hk

/-- Almost all have `k+1` rows or columns that agree up to sign if `a < 1/3`. For `a > 1/3` almost none has. -/
theorem trit_copy_share (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ) (hk : 0 < k) :
    (a < 1 / 3 → Tendsto (copyShare {1, -1} trit (three a) k) atTop (𝓝 1)) ∧
    (1 / 3 < a → Tendsto (copyShare {1, -1} trit (three a) k) atTop (𝓝 0)) := by
  exact FiniteMath.LawExamples.trit_copy_share ha ha' hk

end FiniteMath.Verification.LawExamples
