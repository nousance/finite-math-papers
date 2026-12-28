module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Definitions for Tikhomirov, "Singularity of random Bernoulli matrices"

Source: K. Tikhomirov, Annals of Mathematics 191 (2020), arXiv:1812.09016v4.
"TeX n" below means line `n` of the arXiv TeX source of version 4. The paper's
statements are numbered `<section>.<counter>`; the counter is shared by
theorems, lemmas, propositions, corollaries and remarks.

## The probability model

Every probability space of the paper is finite (Bernoulli vectors and
matrices, independent uniform points of finite sets of integers, the two-point
rounding variables of Lemma 5.3). A law on a finite type `Ω` is a weight
function `μ : Ω → ℝ`; the probability of an event is the weighted sum of its
indicator (`prob`), the expectation of `f` is `∑ ω, μ ω * f ω` (`expect`).
"`μ` is a probability law" is the separate hypothesis `IsLaw μ`. Independent
random variables `ξ₁, …, ξ_m` are coordinate functions `ω ↦ ξ k (ω k)` on a
product type `∀ k, α k` carrying the product weight `piW μ ω = ∏ k, μ k (ω k)`;
conditioning on some coordinates is the iterated sum (Fubini) for that product.
This is the style of `JSS.hitMass` and `JSS.maskMass` in `FiniteMath/FiniteLaw`
(`prob` and `piW` are the same expressions); they are restated here so that
this directory depends on Mathlib only.

Statements of the paper about arbitrary independent real random variables
(Lemmas 3.1, 3.2, 3.4) are therefore formalized for random variables with
finitely many values. This is the only generality that the paper uses.

No definition below carries a hypothesis on its parameters; ranges such as
`p ∈ (0, 1/2]` are hypotheses of the statements in `Statements.lean`.
-/

namespace Tikhomirov

open Finset

noncomputable section

/-! ## Finite laws -/

open Classical in
/-- The indicator `1_P` of a proposition, as a real number (TeX 309). -/
def ind (P : Prop) : ℝ := if P then 1 else 0

/-- Probability of the event `E` under the weight `μ` on a finite type:
`∑ ω, μ ω * 1_{E ω}`. No assumption on `μ` is built in. -/
def prob {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ ω, μ ω * ind (E ω)

/-- Expectation of `f` under the weight `μ` on a finite type. -/
def expect {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω, μ ω * f ω

/-- `μ` is a probability law on the finite type `Ω`: nonnegative weights of
total mass one. -/
structure IsLaw {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ μ ω
  sum_one : ∑ ω, μ ω = 1

/-- Product weight on `∀ i, α i`: the joint law of independent coordinates,
the `i`-th one with weight `μ i`. -/
def piW {ι : Type*} [Fintype ι] {α : ι → Type*} (μ : ∀ i, α i → ℝ) (ω : ∀ i, α i) : ℝ :=
  ∏ i, μ i (ω i)

/-- The uniform weight on a finite type (zero weight if the type is empty,
because `1 / 0 = 0`). -/
def unif (Ω : Type*) [Fintype Ω] : Ω → ℝ := fun _ => 1 / (Fintype.card Ω : ℝ)

/-! ## Bernoulli vectors and matrices -/

/-- Weight of one Bernoulli(`p`) variable: `true` (the value `1`) has weight
`p`, `false` (the value `0`) has weight `1 - p` (TeX 112, 317-318). -/
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The real value `0` or `1` of a bit. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- Weight of a vector of independent Bernoulli(`p`) variables indexed by `ι`:
`∏ i, bern p (v i)`, which equals `p^{Σ v} (1-p)^{n - Σ v}`, the weight written
out in TeX 259-260 and TeX 559-560. -/
def bernVec (p : ℝ) (ι : Type*) [Fintype ι] : (ι → Bool) → ℝ :=
  piW fun _ => bern p

/-- Weight of a matrix of independent Bernoulli(`p`) entries with rows indexed
by `ι` and columns by `κ` (TeX 111-112, 317-318). By definition it is the
product over the rows of `bernVec p κ`, so the rows are independent Bernoulli
vectors in the sense of `piW`. The matrix `B_n(p)` is the case `ι = κ = Fin n`.
The matrix `B_n^1(p)` of TeX 319-320 (`B_n(p)` with its last row removed) is
modelled as the case `ι = Fin (n - 1)`, `κ = Fin n`: the paper only ever uses
the law of `B_n^1(p)`, which is that of an `(n-1) × n` matrix of independent
Bernoulli(`p`) entries. -/
def bernMat (p : ℝ) (ι κ : Type*) [Fintype ι] [Fintype κ] : (ι → κ → Bool) → ℝ :=
  piW fun _ => bernVec p κ

/-- The random sum `∑ i, b_i x_i` as a function of the outcome `v` of the
Bernoulli vector `b`. -/
def bsum {ι : Type*} [Fintype ι] (x : ι → ℝ) (v : ι → Bool) : ℝ :=
  ∑ i, bit (v i) * x i

/-- The real matrix `B + s 1 1ᵀ` for an outcome `M` of a Bernoulli matrix
(TeX 114, 397): entry `(i, j)` is `M i j + s`. -/
def shiftMat {m n : ℕ} (s : ℝ) (M : Fin m → Fin n → Bool) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => bit (M i j) + s

/-- The `±1` matrix of an outcome: `true ↦ 1`, `false ↦ -1` (TeX 73, 83-88). -/
def signMat {n : ℕ} (M : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if M i j then 1 else -1

/-! ## The Lévy concentration function -/

/-- The Lévy concentration function `L(X, t) = sup_λ P{|X - λ| ≤ t}` of a
real random variable `X` on a finite type with weight `μ` (TeX 215-216,
322-323). The paper defines it for `t ≥ 0`; for `t < 0` this definition gives
`0`. The supremum is over all real `λ`; the function of `λ` takes finitely
many values, so the supremum is a maximum (`Levy.lean`, `exists_levy_eq`). -/
def levy {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  ⨆ lam : ℝ, prob μ fun ω => |X ω - lam| ≤ t

/-- `L(∑ i, b_i x_i, t)` for independent Bernoulli(`p`) variables `b_i`: the
quantity written `L_b` in TeX 257-263. -/
def bernLevy (p : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (t : ℝ) : ℝ :=
  levy (bernVec p ι) (bsum x) t

/-! ## Euclidean notions, written out -/

/-- The Euclidean norm `‖x‖₂` (TeX 295-297). It is written out because the
norm instance on `ι → ℝ` in Mathlib is the supremum norm. -/
def l2norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- The unit sphere `S^{n-1}` of `ℝⁿ` (TeX 302). -/
def sphere (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, x i ^ 2 = 1}

open Classical in
/-- The number of nonzero coordinates of `y`. TeX 303 calls this number
`supp y`; TeX 336 writes it `|supp y|`. -/
def suppCard {ι : Type*} [Fintype ι] (y : ι → ℝ) : ℕ := (univ.filter fun i => y i ≠ 0).card

/-- Compressible vectors `Comp_n(δ, ν)` (TeX 335-337): unit vectors `x` for
which there is `y ∈ ℝⁿ` with at most `δ n` nonzero coordinates and
`‖x - y‖₂ ≤ ν`. -/
def Comp (n : ℕ) (δ ν : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ sphere n ∧ ∃ y : Fin n → ℝ, (suppCard y : ℝ) ≤ δ * n ∧ l2norm (x - y) ≤ ν}

/-- Incompressible vectors `Incomp_n(δ, ν) = S^{n-1} \ Comp_n(δ, ν)`
(TeX 338-339). -/
def Incomp (n : ℕ) (δ ν : ℝ) : Set (Fin n → ℝ) := sphere n \ Comp n δ ν

/-- The smallest singular value, in the form the paper says it relies on
(TeX 306-307): `s_min(A) = min_{x ∈ S^{n-1}} ‖A x‖₂`, here as an infimum (it is
attained when `n ≥ 1`, by compactness; that is not proved in this tranche).
That this equals the least singular value in the sense of the spectrum of
`Aᵀ A` is not stated or used. For `n = 0` the infimum is over the empty set and
equals `0`. -/
def smin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf ((fun x => l2norm (A.mulVec x)) '' sphere n)

/-- The spectral norm `‖A‖ = sup_{x ∈ S^{n-1}} ‖A x‖₂` (TeX 306). For `n = 0`
it is `0`. -/
def opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup ((fun x => l2norm (A.mulVec x)) '' sphere n)

/-! ## The threshold of Section 5 -/

/-- The threshold `T_p(x, L)` (TeX 210-214 and 1529-1532): the supremum of all
`t ∈ (0, 1]` with `L(∑ b_i x_i, t) > L t`. The paper defines it for
`p ∈ (0, 1/2]`, `x ∈ S^{n-1}`, `L > 0`. The set is bounded above by `1`; it is
nonempty when `0 ≤ p < 1` and `L > 0` (every small `t` belongs to it, because
`L(·, t) ≥ (1-p)^n`), so no convention for the empty supremum matters in the
paper's range (for the record, `sSup ∅ = 0` in `ℝ`). The supremum need not be
attained. -/
def threshold (p : ℝ) {n : ℕ} (x : Fin n → ℝ) (L : ℝ) : ℝ :=
  sSup {t : ℝ | 0 < t ∧ t ≤ 1 ∧ L * t < bernLevy p x t}

/-! ## Objects of Section 4 -/

/-- An integer interval `ℤ ∩ [a, b]`. -/
def IsInterval (S : Finset ℤ) : Prop := ∃ a b : ℤ, S = Finset.Icc a b

/-- A union of two integer intervals. The paper (TeX 533) does not say whether
the two intervals must be disjoint or nonempty. In `Admissible` this makes no
difference: an origin-symmetric set of at least two elements that misses
`[-N, N]` (with `N ≥ 0`) and is a union of two intervals is
`[-b, -a] ∪ [a, b]` with `N < a ≤ b`. -/
def IsTwoIntervals (S : Finset ℤ) : Prop :=
  ∃ a b c d : ℤ, S = Finset.Icc a b ∪ Finset.Icc c d

/-- `(N, n, K, δ)`-admissible sets (TeX 527-537). The subset
`𝒜 = A₁ × ⋯ × A_n` of `ℤⁿ` is represented by the family `A` of its factors,
with the paper's index `i ∈ {1, …, n}` equal to `(i : ℕ) + 1` for `i : Fin n`;
so "`i > δ n`" is `δ * n < i + 1`. The five fields are the five bullets, in
order. The paper's standing assumptions `N, n ≥ 1`, `δ ∈ (0, 1]`, `K ≥ 1`
(TeX 527) are not part of this predicate: later statements of the paper use it
with other ranges (`K > 0` in Proposition 4.5, TeX 740-741), so the ranges are
hypotheses of each statement. `Finset.card` of the union is the "total
cardinality" of TeX 533 (see `IsTwoIntervals`). -/
structure Admissible (N n : ℕ) (K δ : ℝ) (A : Fin n → Finset ℤ) : Prop where
  /-- every `A_i` is origin-symmetric -/
  symm : ∀ i, ∀ a ∈ A i, -a ∈ A i
  /-- `A_i` is an integer interval of cardinality at least `2N + 1` for `i > δ n` -/
  interval : ∀ i : Fin n, δ * n < (i : ℝ) + 1 → IsInterval (A i) ∧ 2 * N + 1 ≤ (A i).card
  /-- `A_i` is a union of two integer intervals of total cardinality at least
  `2N` and `A_i ∩ [-N, N] = ∅`, for `i ≤ δ n` -/
  twoIntervals : ∀ i : Fin n, (i : ℝ) + 1 ≤ δ * n →
    IsTwoIntervals (A i) ∧ 2 * N ≤ (A i).card ∧ ∀ a ∈ A i, a ∉ Finset.Icc (-(N : ℤ)) N
  /-- `|A₁| ⋯ |A_n| ≤ (K N)^n` -/
  card_le : (∏ i, ((A i).card : ℝ)) ≤ (K * N) ^ n
  /-- `max A_i < n N` for all `i` -/
  max_lt : ∀ i, ∀ a ∈ A i, a < (n : ℤ) * N

/-- The law of `(X₁, …, X_n)` with independent coordinates, `X_i` uniform on
`A_i` (TeX 548). An outcome is a point of the product of the subtypes `↥(A i)`;
the integer vector is `fun i => (X i : ℤ)`. Its distribution is the uniform
distribution on `Fintype.piFinset A`, the set `𝒜` of the paper. -/
def unifBox {n : ℕ} (A : Fin n → Finset ℤ) : (∀ i, ↥(A i)) → ℝ :=
  piW fun i => unif ↥(A i)

/-- The Bernoulli average of `f : ℤ → ℝ` along integers `x`:
`t ↦ E_b f(t + ∑ j, b_j x_j) = ∑_v p^{Σv}(1-p)^{ℓ-Σv} f(t + ∑ j, v_j x_j)`,
the right-hand side of TeX 556-561 for a realization `x` of `(X₁, …, X_ℓ)`. -/
def bernAvg (p : ℝ) (f : ℤ → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℤ) (t : ℤ) :
    ℝ :=
  ∑ v : ι → Bool, bernVec p ι v * f (t + ∑ j, if v j then x j else 0)

/-- The function `f_{𝒜,p,ℓ}` of TeX 556-561 at a realization `x ∈ ℤⁿ` of
`(X₁, …, X_n)`: the Bernoulli average along the first `ℓ` coordinates of `x`.
For `ℓ = n` this is `bernAvg p f x` up to the identification
`Fin.castLE le_rfl = id`; the statements of Theorem 4.2 use `bernAvg p f x`
directly. -/
def fAvg (p : ℝ) (f : ℤ → ℝ) {n : ℕ} (x : Fin n → ℤ) (ℓ : ℕ) (h : ℓ ≤ n) : ℤ → ℝ :=
  bernAvg p f fun j : Fin ℓ => x (Fin.castLE h j)

/-- `‖g‖_∞ = sup_t |g t|` for `g : ℤ → ℝ` (TeX 296-297). It is used only for
bounded `g`. -/
def linfNorm (g : ℤ → ℝ) : ℝ := ⨆ t : ℤ, |g t|

/-- A non-negative function in `ℓ₁(ℤ)` with `‖f‖₁ = 1` (TeX 298, 576). -/
def IsL1Density (f : ℤ → ℝ) : Prop :=
  (∀ t, 0 ≤ f t) ∧ Summable f ∧ ∑' t, f t = 1

/-- "`log₂ f` is `η`-Lipschitz" (TeX 299-300 and 576-577):
`|log₂ f(t) - log₂ f(t+1)| ≤ η` for all `t ∈ ℤ`.

Choice made here: the predicate also requires `f t > 0` for all `t`. The paper
applies the notion to non-negative `f` and does not say what `log₂ 0` is. With
`log₂ 0 = -∞` a non-negative `f ≠ 0` whose logarithm is Lipschitz has no zero,
which is the reading taken. Without the positivity clause the Lean expression
would be wrong: `Real.logb 2 0 = 0`, so the indicator of `{0}` would have a
`0`-Lipschitz logarithm, and that function is the paper's own counterexample
to Theorem 4.2 without the Lipschitz hypothesis (TeX 591-601). -/
def LogLipschitz (η : ℝ) (f : ℤ → ℝ) : Prop :=
  (∀ t, 0 < f t) ∧ ∀ t, |Real.logb 2 (f t) - Real.logb 2 (f (t + 1))| ≤ η

/-! ## Objects of Section 5 -/

/-- The integer interval `[-⌈r⌉ - 1, ⌈r⌉ + 1]` (TeX 1870-1871, 1876-1877,
1880-1881). -/
def boxRange (r : ℝ) : Finset ℤ := Finset.Icc (-⌈r⌉ - 1) (⌈r⌉ + 1)

/-- The removed interval `[1 - ⌊ν/T⌋, ⌊ν/T⌋ - 1]` (TeX 1872, 1882). It is
empty when `⌊ν/T⌋ ≤ 0`. -/
def boxHole (ν T : ℝ) : Finset ℤ := Finset.Icc (1 - ⌊ν / T⌋) (⌊ν / T⌋ - 1)

/-- For a 1-based index `i` with `2 ≤ i ≤ δ n`, the integer `j ≥ 1` with
`2^{-j} δ n < i ≤ 2^{-j+1} δ n` (TeX 1869), computed as
`⌊log₂(δ n / i)⌋ + 1`. -/
def blockIndex (δ : ℝ) (n i : ℕ) : ℕ := ⌊Real.logb 2 (δ * n / i)⌋₊ + 1

/-- The factors `A_i` of the set `𝒜(n, δ, ν, T) ⊂ ℤⁿ` of TeX 1862-1884, with
the paper's index `i` equal to `(i : ℕ) + 1`:

* `A₁ = [-⌈2√n/T⌉ - 1, ⌈2√n/T⌉ + 1] \ [1 - ⌊ν/T⌋, ⌊ν/T⌋ - 1]`;
* for `i > δ n`: `A_i = [-⌈√8/(√δ T)⌉ - 1, ⌈√8/(√δ T)⌉ + 1]`;
* for `2^{-j} δ n < i ≤ 2^{-j+1} δ n` with `1 ≤ j ≤ log₂(δ n)`:
  `A_i = [-⌈2^{(j+3)/2}/(√δ T)⌉ - 1, ⌈2^{(j+3)/2}/(√δ T)⌉ + 1] \ [1 - ⌊ν/T⌋, ⌊ν/T⌋ - 1]`.

The paper defines the set for `n ≥ 2`, `δ ∈ [1/n, 1/2]`, `ν ∈ (0, 1]`,
`T ∈ (0, 1]`, `ν/T ≥ 2`. In that range the three cases are disjoint and cover
all indices: the third bullet covers exactly `2 ≤ i ≤ δ n` (the blocks for
`j = 1, …, ⌊log₂(δ n)⌋` tile `(2^{-j₀} δ n, δ n]` and `1 ≤ 2^{-j₀} δ n < 2`),
and `j` is then `blockIndex δ n i`. Outside the paper's range the definition
below is by the same formulas, with the case `i = 1` tested first and the case
`i > δ n` second; Corollary 5.5 is stated in the paper for every `T > 0`
(TeX 1890), which is outside the range in which the paper defines the set, and
is read with these formulas. -/
def boxA (n : ℕ) (δ ν T : ℝ) (i : Fin n) : Finset ℤ :=
  if (i : ℕ) = 0 then boxRange (2 * Real.sqrt n / T) \ boxHole ν T
  else if δ * n < (i : ℝ) + 1 then boxRange (Real.sqrt 8 / (Real.sqrt δ * T))
  else boxRange ((2 : ℝ) ^ (((blockIndex δ n ((i : ℕ) + 1) : ℝ) + 3) / 2) / (Real.sqrt δ * T))
    \ boxHole ν T

/-- The four properties (TeX 1790-1804) of the integer vector `Y(p, x, L, s)`
constructed after Lemma 5.3 (TeX 1785-1806), for given values `C`, `c` of the
constants `C_{5.3}`, `c_{5.3}` of that lemma. The paper fixes one vector with
these properties for each `(p, x, L, s)` and calls it `Y(p, x, L, s)`; here the
properties are a predicate on a candidate `Y`, and statements about
`Y(p, x, L, s)` are made for every `Y` satisfying it. -/
structure IsSpv (C c p : ℝ) {n : ℕ} (x : Fin n → ℝ) (L s : ℝ) (Y : Fin n → ℤ) : Prop where
  /-- `‖(√n / T_p(x,L)) x - Y‖_∞ ≤ 1` -/
  close : ∀ i, |Real.sqrt n / threshold p x L * x i - Y i| ≤ 1
  /-- `P{|∑ b_i Y_i + (s √n / T_p(x,L)) ∑ x_i| ≤ t} ≤ (C L T_p(x,L) / √n) t` for `t ≥ √n` -/
  smallBall : ∀ t : ℝ, Real.sqrt n ≤ t →
    prob (bernVec p (Fin n))
        (fun v => |bsum (fun i => (Y i : ℝ)) v
          + s * Real.sqrt n / threshold p x L * ∑ i, x i| ≤ t)
      ≤ C * L * threshold p x L / Real.sqrt n * t
  /-- `L(∑ b_i Y_i, √n) ≥ c L T_p(x,L)` -/
  levy_ge : c * L * threshold p x L ≤ bernLevy p (fun i => (Y i : ℝ)) (Real.sqrt n)
  /-- `|(√n / T_p(x,L)) ∑ x_i - ∑ Y_i| ≤ C √n` -/
  sum_close : |Real.sqrt n / threshold p x L * ∑ i, x i - ∑ i, (Y i : ℝ)| ≤ C * Real.sqrt n

end

end Tikhomirov
