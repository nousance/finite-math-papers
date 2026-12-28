module

public import Review.Tikhomirov.Defs
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

/-!
# Statements of Tikhomirov, "Singularity of random Bernoulli matrices"

Each statement of the paper is a named proposition, `def … : Prop`. A
definition asserts nothing: the statements proved so far are listed in
`README.md` and their proofs are theorems named `…_holds` in other files of
this directory. "TeX n" is line `n` of the arXiv source (v4).

Conventions.

* The paper's "there are constants depending only on …" is the order of the
  quantifiers: a constant is introduced after exactly the parameters it may
  depend on. "For all sufficiently large `n`" is an explicit threshold `n₀`.
* Random variables have finitely many values (see `Defs.lean`). Where the
  paper's statement is about arbitrary independent random variables
  (Lemmas 3.1, 3.2, 3.4) the proposition below is the restriction to finitely
  supported ones, with the types of outcomes in `Type` (universe `0`).
  Independent variables `ξ₁, …, ξ_m` are `ω ↦ ξ k (ω k)` on `∀ k, α k` with the
  product weight `piW μ`; every independent family of finitely supported
  variables has the joint law of such a family.
* Real powers with real exponents are `Real.rpow`; an inequality `a ≤ b / c`
  of the paper in which `c` may vanish is written `a * c ≤ b`.
* Constants of Lemma 5.3 that occur in later statements (the vector
  `Y(p, x, L, s)`) are parameters `C₅₃ c₅₃` of those statements.
-/

namespace Tikhomirov.Statements

open Finset

noncomputable section

/-! ## Section 1: the main theorem -/

/-- **Theorem A** (TeX 108-118). For every `p ∈ (0, 1/2]` and `ε > 0` there are
`n_{p,ε}, C_{p,ε} > 0` depending only on `p` and `ε` such that for
`n ≥ n_{p,ε}`, every `s ∈ [-1, 0]` and every `t > 0`,
`P{s_min(B_n(p) + s 1 1ᵀ) ≤ t/√n} ≤ (1 - p + ε)^n + C_{p,ε} t`.
`s_min` is `smin` of `Defs.lean` (the infimum of `‖A x‖₂` over the sphere). -/
def theoremA : Prop :=
  ∀ p ε : ℝ, 0 < p → p ≤ 1 / 2 → 0 < ε →
    ∃ n₀ : ℕ, ∃ C : ℝ, 0 < n₀ ∧ 0 < C ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ s : ℝ, -1 ≤ s → s ≤ 0 → ∀ t : ℝ, 0 < t →
        prob (bernMat p (Fin n) (Fin n))
            (fun M => smin (shiftMat s M) ≤ t / Real.sqrt n)
          ≤ (1 - p + ε) ^ n + C * t

/-- The consequence drawn in TeX 119-123:
`P{B_n(p) is singular} = (1 - p + o(1))^n` for fixed `p ∈ (0, 1/2]`. The lower
bound is written in the explicit form given in TeX 119 (the first column is
zero with probability `(1 - p)^n`); the upper bound is Theorem A at `s = 0`,
`t → 0`. Singular means determinant zero. -/
def singularityBernoulli : Prop :=
  ∀ p ε : ℝ, 0 < p → p ≤ 1 / 2 → 0 < ε →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (1 - p) ^ n ≤ prob (bernMat p (Fin n) (Fin n)) (fun M => (shiftMat 0 M).det = 0) ∧
      prob (bernMat p (Fin n) (Fin n)) (fun M => (shiftMat 0 M).det = 0) ≤ (1 - p + ε) ^ n

/-- The conjecture (TeX 96-99) settled by the paper (TeX 74, 124): for the
`n × n` matrix `M_n` with independent uniform `±1` entries,
`P{M_n is singular} = (1/2 + o(1))^n`. Written as: for every `ε > 0` and all
large `n`, `(1/2 - ε)^n ≤ P ≤ (1/2 + ε)^n`. -/
def singularitySigns : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (1 / 2 - ε) ^ n ≤ prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun M => (signMat M).det = 0) ∧
      prob (bernMat (1 / 2) (Fin n) (Fin n)) (fun M => (signMat M).det = 0) ≤ (1 / 2 + ε) ^ n

/-! ## Section 2: Theorem B -/

/-- The set `{-2N, …, -N-1, N+1, …, 2N}^{⌊δn⌋} × {-N, …, N}^{n-⌊δn⌋}` of
Theorem B (TeX 275-276), as its family of factors. -/
def theoremBBox (n N : ℕ) (δ : ℝ) (i : Fin n) : Finset ℤ :=
  if (i : ℕ) < ⌊δ * n⌋₊ then
    Finset.Icc (-(2 * N : ℤ)) (-(N : ℤ) - 1) ∪ Finset.Icc ((N : ℤ) + 1) (2 * N)
  else Finset.Icc (-(N : ℤ)) N

/-- **Theorem B** (TeX 267-284), the illustration of Theorem 4.2 given in the
introduction. `L_B` depends only on `δ, ε, p` and not on `M`: it is introduced
before `M`. -/
def theoremB : Prop :=
  ∀ δ p ε : ℝ, 0 < δ → δ ≤ 1 → 0 < p → p ≤ 1 / 2 → 0 < ε → ε < p →
    ∃ L : ℝ, 0 < L ∧ ∀ M : ℝ, 1 ≤ M →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ n N : ℕ, n₀ ≤ n → 1 ≤ N → (N : ℝ) ≤ ((1 - p + ε) ^ n)⁻¹ →
          prob (unifBox (theoremBBox n N δ))
              (fun X => L / N < bernLevy p (fun i => ((X i : ℤ) : ℝ)) (Real.sqrt n))
            ≤ Real.exp (-(M * n))

/-! ## Section 3: preliminaries -/

/-- **Lemma 3.1** (Lévy–Kolmogorov–Rogozin; TeX 325-332; cited from Rogozin
1961, not proved in the paper). There is a universal `C > 0` such that for
independent `ξ₁, …, ξ_m`, reals `r₁, …, r_m > 0` and `r ≥ max_i r_i`,
`L(∑ ξ_i, r) ≤ C r / √(∑ (1 - L(ξ_i, r_i)) r_i²)`.

Written without the division (the paper's right-hand side is `+∞` when every
`ξ_i` is constant). The hypothesis `0 ≤ r` is implied by the others when
`m ≥ 1`; it is there for `m = 0`, a case the paper does not consider. -/
def lkr : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (α : Fin m → Type) [∀ k, Fintype (α k)] (μ : ∀ k, α k → ℝ),
      (∀ k, IsLaw (μ k)) →
      ∀ (ξ : ∀ k, α k → ℝ) (r : Fin m → ℝ) (R : ℝ),
        (∀ k, 0 < r k) → (∀ k, r k ≤ R) → 0 ≤ R →
        levy (piW μ) (fun ω => ∑ k, ξ k (ω k)) R *
            Real.sqrt (∑ k, (1 - levy (μ k) (ξ k) (r k)) * r k ^ 2)
          ≤ C * R

/-- **Lemma 3.2 (1)** (tensorization; TeX 358-366; the paper cites
Rudelson–Vershynin 2008 for the proof). If `P{|ξ_k| ≤ ε} ≤ K ε` for all
`ε ≥ ε₀` and all `k ≤ m`, then `P{‖(ξ₁, …, ξ_m)‖₂ ≤ ε √m} ≤ (C K ε)^m` for all
`ε ≥ ε₀`, with a universal `C > 0`. -/
def tensorizationOne : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (α : Fin m → Type) [∀ k, Fintype (α k)] (μ : ∀ k, α k → ℝ),
      (∀ k, IsLaw (μ k)) →
      ∀ (ξ : ∀ k, α k → ℝ) (ε₀ K : ℝ), 0 < ε₀ → 0 < K →
        (∀ ε : ℝ, ε₀ ≤ ε → ∀ k, prob (μ k) (fun a => |ξ k a| ≤ ε) ≤ K * ε) →
        ∀ ε : ℝ, ε₀ ≤ ε →
          prob (piW μ) (fun ω => l2norm (fun k => ξ k (ω k)) ≤ ε * Real.sqrt m)
            ≤ (C * K * ε) ^ m

/-- **Lemma 3.2 (2)** (tensorization; TeX 368-372). If `P{|ξ_k| ≤ η} ≤ τ` for
some `η > 0`, `τ > 0` and all `k ≤ m`, then for every `ε ∈ (0, 1]`,
`P{‖(ξ₁, …, ξ_m)‖₂ ≤ η √(ε m)} ≤ (e/ε)^{ε m} τ^{m - ε m}`. -/
def tensorizationTwo : Prop :=
  ∀ (m : ℕ) (α : Fin m → Type) [∀ k, Fintype (α k)] (μ : ∀ k, α k → ℝ),
    (∀ k, IsLaw (μ k)) →
    ∀ (ξ : ∀ k, α k → ℝ) (η τ : ℝ), 0 < η → 0 < τ →
      (∀ k, prob (μ k) (fun a => |ξ k a| ≤ η) ≤ τ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        prob (piW μ) (fun ω => l2norm (fun k => ξ k (ω k)) ≤ η * Real.sqrt (ε * m))
          ≤ (Real.exp 1 / ε) ^ (ε * m) * τ ^ ((m : ℝ) - ε * m)

/-- **Lemma 3.2** (TeX 358-374): both assertions. -/
def tensorization : Prop := tensorizationOne ∧ tensorizationTwo

/-- **Lemma 3.4** (spectral norm; TeX 384-389; the paper cites Vershynin 2012,
Theorem 5.39, for a proof). For `M, L ≥ 1` there is `C_{M,L} > 0` such that for
every `n ≥ 1` and every `n × n` random matrix `A` with i.i.d. entries of zero
mean with `(E|a|^q)^{1/q} ≤ M √q` for all `q ≥ 1`, with probability at least
`1 - exp(-L n)` one has `‖A‖ ≤ C_{M,L} √n`. The entry law is a law `μ` on a
finite type with value function `a`; `q` ranges over the reals `≥ 1`. -/
def spectralNorm : Prop :=
  ∀ M L : ℝ, 1 ≤ M → 1 ≤ L →
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
      ∀ (α : Type) [Fintype α] (μ : α → ℝ), IsLaw μ →
      ∀ a : α → ℝ, (∑ x, μ x * a x = 0) →
        (∀ q : ℝ, 1 ≤ q → (∑ x, μ x * |a x| ^ q) ^ (1 / q) ≤ M * Real.sqrt q) →
        1 - Real.exp (-(L * n)) ≤
          prob (piW fun _ : Fin n => piW fun _ : Fin n => μ)
            (fun ω => opNorm (Matrix.of fun i j => a (ω i j)) ≤ C * Real.sqrt n)

/-- The only instance of Lemma 3.4 that the paper uses (TeX 439-442 and
1989-1991): for `p ∈ (0, 1/2]` there is `C > 0` such that for every `n ≥ 2`,
`P{‖B_n^1(p) - p 1 1ᵀ‖ ≤ C √n} ≥ 1 - 2^{-n}`. The paper lets the constant
depend on `p` (TeX 439) and that is what is stated; since the entries
`b - p` are bounded by `1`, a constant independent of `p` exists. -/
def spectralNormBernoulli : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      1 - (1 / 2 : ℝ) ^ n ≤
        prob (bernMat p (Fin (n - 1)) (Fin n))
          (fun M => opNorm (shiftMat (-p) M) ≤ C * Real.sqrt n)

/-- The claim (TeX 403-407) made inside the proof of Lemma 3.5, for which the
paper refers to the central limit theorem and to Chafaï–Tikhomirov, Lemma 2.1:
for `p ∈ (0, 1/2]` there is `r > 0` depending only on `p` with
`L(∑ b_i x_i, r) ≤ 1 - p` for every unit vector `x`. The dimension `n ≥ 1` is
quantified after `r`. -/
def bernoulliLevyBound : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∀ x ∈ sphere n, bernLevy p x r ≤ 1 - p

/-- **Lemma 3.5** (TeX 392-400). For `p ∈ (0, 1/2]` there is `γ > 0` depending
only on `p` such that for every `ε ∈ (0, 1]`, `n ≥ 2`, `s ∈ ℝ`, `x ∈ S^{n-1}`:
`P{‖(B_n^1(p) + s 1 1ᵀ) x‖₂ ≤ γ √(ε n)} ≤ (e/ε)^{ε(n-1)} (1-p)^{(n-1)(1-ε)}`. -/
def auxSingleVector : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
    ∃ γ : ℝ, 0 < γ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ n : ℕ, 2 ≤ n → ∀ s : ℝ, ∀ x ∈ sphere n,
        prob (bernMat p (Fin (n - 1)) (Fin n))
            (fun M => l2norm ((shiftMat s M).mulVec x) ≤ γ * Real.sqrt (ε * n))
          ≤ (Real.exp 1 / ε) ^ (ε * ((n : ℝ) - 1)) * (1 - p) ^ (((n : ℝ) - 1) * (1 - ε))

/-- **Proposition 3.6** (compressible vectors; TeX 425-434). For `ε ∈ (0, 1]`
and `p ∈ (0, 1/2]` there are `n₀ ∈ ℕ`, `γ > 0`, `δ, ν ∈ (0, 1)` depending only
on `ε` and `p` such that for `n ≥ n₀` and arbitrary `s ∈ ℝ`,
`P{‖(B_n^1(p) + s 1 1ᵀ) x‖₂ ≤ γ √n for some x ∈ Comp_n(δ, ν)} ≤ (1 - p + ε)^n`. -/
def compressible : Prop :=
  ∀ ε p : ℝ, 0 < ε → ε ≤ 1 → 0 < p → p ≤ 1 / 2 →
    ∃ (n₀ : ℕ) (γ δ ν : ℝ), 0 < γ ∧ 0 < δ ∧ δ < 1 ∧ 0 < ν ∧ ν < 1 ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ s : ℝ,
        prob (bernMat p (Fin (n - 1)) (Fin n))
            (fun M => ∃ x ∈ Comp n δ ν,
              l2norm ((shiftMat s M).mulVec x) ≤ γ * Real.sqrt n)
          ≤ (1 - p + ε) ^ n

/-- **Formula (3.1)** of the paper (TeX 342-354, label `eq: comp-incomp`;
cited from Rudelson–Vershynin 2008, formula (3.2) and Lemma 3.5, "invertibility
via distance"; not proved in the paper). For a random `n × n` matrix `A` whose
distribution is invariant under permutations of the columns, a random unit
vector `Y` orthogonal to the first `n - 1` columns of `A`, and `δ, ν ∈ (0, 1)`:
`P{s_min(A) ≤ t/√n} ≤ P{‖A x‖₂ ≤ t/√n for some x ∈ Comp_n(δ, ν)}
  + δ⁻¹ P{|⟨col_n(A), Y⟩| ≤ t/ν}`.

The size is `n + 1` so that there is a last column. The random matrix is a
function `A` on a finite law `μ`; invariance is equality of the probabilities
of every event after permuting columns; `Y` is any function of the outcome
with the two stated properties (the paper's further requirement, TeX 1939,
that `Y` be a function of the first `n - 1` columns is used elsewhere, not
for this inequality). Only the outer inequality of the display is stated. -/
def compIncompReduction : Prop :=
  ∀ (n : ℕ) (Ω : Type) [Fintype Ω] (μ : Ω → ℝ), IsLaw μ →
    ∀ A : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ (σ : Equiv.Perm (Fin (n + 1))) (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → Prop),
        prob μ (fun ω => E ((A ω).submatrix id σ)) = prob μ (fun ω => E (A ω))) →
    ∀ Y : Ω → Fin (n + 1) → ℝ, (∀ ω, Y ω ∈ sphere (n + 1)) →
      (∀ ω, ∀ j : Fin (n + 1), j ≠ Fin.last n → ∑ i, A ω i j * Y ω i = 0) →
    ∀ δ ν t : ℝ, 0 < δ → δ < 1 → 0 < ν → ν < 1 → 0 < t →
      prob μ (fun ω => smin (A ω) ≤ t / Real.sqrt ((n : ℝ) + 1))
        ≤ prob μ (fun ω => ∃ x ∈ Comp (n + 1) δ ν,
              l2norm ((A ω).mulVec x) ≤ t / Real.sqrt ((n : ℝ) + 1))
          + δ⁻¹ * prob μ (fun ω => |∑ i, A ω i (Fin.last n) * Y ω i| ≤ t / ν)

/-! ## Section 4: random averaging -/

/-- **Theorem 4.2** (random averaging; TeX 566-582). For `δ ∈ (0, 1]`,
`p ∈ (0, 1/2]`, `ε ∈ (0, p)`, `K, M ≥ 1` there are `n₀ ≥ 1` and `η ∈ (0, 1]`
depending on `δ, ε, p, K, M` and `L > 0` depending only on `δ, ε, p, K` such
that: for `n ≥ n₀`, `1 ≤ N ≤ (1-p+ε)^{-n}`, an `(N, n, K, δ)`-admissible set
`𝒜` and a non-negative `f ∈ ℓ₁(ℤ)` with `‖f‖₁ = 1` and `log₂ f` `η`-Lipschitz,
`P{‖f_{𝒜,p,n}‖_∞ > L (N √n)^{-1}} ≤ exp(-M n)`.

Order of the constants: `L` is introduced before `M`, and `n₀`, `η` after `M`.
The paper says (TeX 570-572) "`L = L(δ,ε,p,K) > 0` depending **only** on
`δ, ε, p, K` (and not on `M`)", and (TeX 584-587) "the bound `L (N√n)^{-1}` on
the `ℓ_∞`-norm of the averaged function does not depend on the parameter `M`
which controls the probability estimate". The probability is over
`X = (X₁, …, X_n)` with independent `X_i` uniform on `A_i` (TeX 548), and
`f_{𝒜,p,n}` at the outcome `X` is `bernAvg p f X` (TeX 556-561). -/
def averaging : Prop :=
  ∀ δ p ε K : ℝ, 0 < δ → δ ≤ 1 → 0 < p → p ≤ 1 / 2 → 0 < ε → ε < p → 1 ≤ K →
    -- `L` depends only on `δ, ε, p, K`: it is chosen here, before `M`
    ∃ L : ℝ, 0 < L ∧ ∀ M : ℝ, 1 ≤ M →
      ∃ n₀ : ℕ, ∃ η : ℝ, 1 ≤ n₀ ∧ 0 < η ∧ η ≤ 1 ∧
        ∀ n N : ℕ, n₀ ≤ n → 1 ≤ N → (N : ℝ) ≤ ((1 - p + ε) ^ n)⁻¹ →
        ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
        ∀ f : ℤ → ℝ, IsL1Density f → LogLipschitz η f →
          prob (unifBox A)
              (fun X => L / (N * Real.sqrt n) < linfNorm (bernAvg p f fun i => (X i : ℤ)))
            ≤ Real.exp (-(M * n))

open Classical in
/-- **Corollary 4.3** (anticoncentration on lattice points; TeX 607-620). For
`δ, ε ∈ (0, 1]`, `p ∈ (0, 1/2]`, `K, M ≥ 1` there are `n₀ ≥ 1` depending on
`δ, ε, p, K, M` and `L > 0` depending only on `δ, ε, p, K` such that for
`n ≥ n₀`, `1 ≤ N ≤ (1-p+ε)^{-n}` and an `(N, n, K, δ)`-admissible set `𝒜`,
`|{x ∈ 𝒜 : L(∑ b_i x_i, √n) ≥ L N^{-1}}| ≤ e^{-M n} |𝒜|`.

Order of the constants as in Theorem 4.2: `L` before `M` (TeX 610-612: "`L`
… depending only on `δ, ε, p, K` (and not on `M`)"). Here `ε` ranges over
`(0, 1]`, as in the paper, although Theorem 4.2 requires `ε < p`. The set `𝒜`
is `Fintype.piFinset A`. -/
def anticoncentration : Prop :=
  ∀ δ ε p K : ℝ, 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 → 0 < p → p ≤ 1 / 2 → 1 ≤ K →
    -- `L` depends only on `δ, ε, p, K`: it is chosen here, before `M`
    ∃ L : ℝ, 0 < L ∧ ∀ M : ℝ, 1 ≤ M →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ n N : ℕ, n₀ ≤ n → 1 ≤ N → (N : ℝ) ≤ ((1 - p + ε) ^ n)⁻¹ →
        ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
          (((Fintype.piFinset A).filter fun x : Fin n → ℤ =>
              L / N ≤ bernLevy p (fun i => (x i : ℝ)) (Real.sqrt n)).card : ℝ)
            ≤ Real.exp (-(M * n)) * ((Fintype.piFinset A).card : ℝ)

/-- **Lemma 4.4** (TeX 683-693). There is a universal `C > 0` such that: for
`p ∈ (0, 1)`, `δ₀ ∈ (0, 1)`, a non-negative `f` with `‖f‖₁ = 1`, an
`(N, n, K, δ)`-admissible `𝒜` with `δ ∈ [δ₀, 1)`, `n ≥ 1/δ₀`, and `ℓ > δ₀ n`,
for every point `x ∈ 𝒜` ("deterministically"):
`∑_{t ∈ I} f_{𝒜,p,ℓ}(t) ≤ C / √(δ₀ n min(p, 1-p))` for every integer interval
`I` with `|I| ≤ N`, and
`∑_{t ∈ J} f_{𝒜,p,ℓ}(t) ≤ 2 C |J| / (√(δ₀ n min(p, 1-p)) N)` for every integer
interval `J` with `|J| ≥ N`. The paper says "for some parameters `N`, …, `K`";
the standing ranges `N ≥ 1`, `K ≥ 1` of TeX 527 are taken, and `ℓ ≤ n`. -/
def auxSimpleAC : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (p δ₀ δ K : ℝ) (N n ℓ : ℕ) (hℓ : ℓ ≤ n),
      0 < p → p < 1 → 0 < δ₀ → δ₀ < 1 → δ₀ ≤ δ → δ < 1 → 1 ≤ N → 1 ≤ K →
      1 / δ₀ ≤ n → δ₀ * n < ℓ →
      ∀ f : ℤ → ℝ, IsL1Density f →
      ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
      ∀ x : Fin n → ℤ, (∀ i, x i ∈ A i) →
        (∀ a b : ℤ, (Finset.Icc a b).card ≤ N →
          ∑ t ∈ Finset.Icc a b, fAvg p f x ℓ hℓ t
            ≤ C / Real.sqrt (δ₀ * n * min p (1 - p))) ∧
        (∀ a b : ℤ, N ≤ (Finset.Icc a b).card →
          ∑ t ∈ Finset.Icc a b, fAvg p f x ℓ hℓ t
            ≤ 2 * C * (Finset.Icc a b).card / (Real.sqrt (δ₀ * n * min p (1 - p)) * N))

/-- **Proposition 4.5** (rough decay; TeX 731-747). For `M > 0`,
`p ∈ (0, 1/2]`, `δ ∈ (0, 1)`, `ε ∈ (0, p)` there are `L > 0` and `n₀ ∈ ℕ`
(both depending on `M, p, δ, ε`) such that for a non-negative `f` with
`‖f‖₁ = 1`, `n ≥ n₀`, `n/2 ≤ ℓ ≤ n` and an `(N, n, K, δ)`-admissible `𝒜` with
`N ≤ 2^n` and `K > 0`:
`P{‖f_{𝒜,p,ℓ}‖_∞ > max(L (N√n)^{-1}, (1-p+ε)^ℓ ‖f‖_∞)} ≤ exp(-M n)`.
Here `L` may depend on `M`. The standing `N ≥ 1` of TeX 527 is taken. -/
def roughDecay : Prop :=
  ∀ M p δ ε : ℝ, 0 < M → 0 < p → p ≤ 1 / 2 → 0 < δ → δ < 1 → 0 < ε → ε < p →
    ∃ L : ℝ, ∃ n₀ : ℕ, 0 < L ∧
      ∀ f : ℤ → ℝ, IsL1Density f →
      ∀ (n ℓ N : ℕ) (hℓ : ℓ ≤ n) (K : ℝ), n₀ ≤ n → (n : ℝ) / 2 ≤ ℓ → 1 ≤ N → N ≤ 2 ^ n →
        0 < K →
      ∀ A : Fin n → Finset ℤ, Admissible N n K δ A →
        prob (unifBox A)
            (fun X => max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * linfNorm f)
              < linfNorm (fAvg p f (fun i => (X i : ℤ)) ℓ hℓ))
          ≤ Real.exp (-(M * n))

/-! ## Section 5: proof of Theorem A -/

/-- The remark of TeX 1533, "Note that `T_p(x, L) ≥ (1/L)(1-p)^n`", in the form
in which it is true: `T_p(x, L) ≥ min(1, (1-p)^n / L)`. The literal inequality
fails when `L < (1-p)^n`, because `T_p(x, L) ≤ 1` by definition; it holds for
`L ≥ 1`, which is how the paper uses the threshold. See `Threshold.lean`. -/
def thresholdLower : Prop :=
  ∀ (n : ℕ) (p L : ℝ) (x : Fin n → ℝ), 0 < p → p ≤ 1 / 2 → 0 < L → x ∈ sphere n →
    min 1 ((1 - p) ^ n / L) ≤ threshold p x L

/-- **Lemma 5.1** (threshold of incompressible vectors; TeX 1536-1542). For
`p ∈ (0, 1/2]`, `δ, ν ∈ (0, 1]` there are `K > 0` and `L₀ ≥ 1` depending on
`p, δ, ν` such that for `n ≥ 2`, `L ≥ L₀` and `x ∈ Incomp_n(δ, ν)`:
`T_p(x, L) ≤ K / √n`. -/
def thresholdBound : Prop :=
  ∀ p δ ν : ℝ, 0 < p → p ≤ 1 / 2 → 0 < δ → δ ≤ 1 → 0 < ν → ν ≤ 1 →
    ∃ K L₀ : ℝ, 0 < K ∧ 1 ≤ L₀ ∧
      ∀ n : ℕ, 2 ≤ n → ∀ L : ℝ, L₀ ≤ L → ∀ x ∈ Incomp n δ ν,
        threshold p x L ≤ K / Real.sqrt n

/-- **Lemma 5.3** (randomized rounding; TeX 1597-1613) with given values `C`,
`c` of its two universal constants. If `P{|∑ b_i y_i - λ| ≤ t} ≤ L t` for all
`t ≥ √n`, there is `y' ∈ ℤⁿ` with `‖y - y'‖_∞ ≤ 1`,
`P{|∑ b_i y'_i - λ| ≤ t} ≤ C L t` for all `t ≥ √n`,
`L(∑ b_i y'_i, √n) ≥ c L(∑ b_i y_i, √n)` and `|∑ y_i - ∑ y'_i| ≤ C √n`. -/
def magicVectorWith (C c : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 < p → p ≤ 1 / 2 →
  ∀ (y : Fin n → ℝ) (L lam : ℝ), 0 < L →
    (∀ t : ℝ, Real.sqrt n ≤ t →
      prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ t) ≤ L * t) →
    ∃ y' : Fin n → ℤ,
      (∀ i, |y i - y' i| ≤ 1) ∧
      (∀ t : ℝ, Real.sqrt n ≤ t →
        prob (bernVec p (Fin n)) (fun v => |bsum (fun i => (y' i : ℝ)) v - lam| ≤ t)
          ≤ C * L * t) ∧
      c * bernLevy p y (Real.sqrt n) ≤ bernLevy p (fun i => (y' i : ℝ)) (Real.sqrt n) ∧
      |∑ i, y i - ∑ i, (y' i : ℝ)| ≤ C * Real.sqrt n

/-- **Lemma 5.3** (TeX 1597-1613): the universal constants exist. -/
def magicVector : Prop := ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ magicVectorWith C c

/-- **The vector `Y(p, x, L, s)`** (TeX 1785-1806, unnumbered). For
`p ∈ (0, 1/2]`, `s ∈ [-1, 0]`, `x ∈ S^{n-1}` and `L ≥ 1` there is an integer
vector with the four properties `IsSpv` (TeX 1790-1804), `C`, `c` being the
constants of Lemma 5.3. The paper then fixes one such vector for each
`(p, x, L, s)`. The paper derives this from Lemma 5.3 "by the definition of
the threshold"; see `README.md` for what that step needs. -/
def spvExists (C c : ℝ) : Prop :=
  ∀ (n : ℕ) (p s L : ℝ), 0 < p → p ≤ 1 / 2 → -1 ≤ s → s ≤ 0 → 1 ≤ L →
    ∀ x ∈ sphere n, ∃ Y : Fin n → ℤ, IsSpv C c p x L s Y

/-- **Lemma 5.4** (special permutations; TeX 1810-1821) for given constants:
`C₅₃`, `c₅₃` of Lemma 5.3 (they enter through `Y(p, x, L, s)`) and the value
`C₅₄` of the universal constant of this lemma. For `n ≥ 2` there is a set `Π`
of permutations of `[n]` with `|Π| ≤ C₅₄^n` such that for `p ∈ (0, 1/2]`,
`δ ∈ (0, 1/2]`, `s ∈ [-1, 0]`, `ν ∈ (0, 1]`, `L ≥ 1`, `x ∈ Incomp_n(δ, ν)` there
is `σ ∈ Π` for which `ỹ_i = Y_{σ(i)}(p, x, L, s)` satisfies
`|ỹ_i| > ν / T_p(x,L) - 1` for `i ≤ δ n` and
`|ỹ_i| ≤ 2^{(j+1)/2} / (√δ T_p(x,L)) + 1` for `i > 2^{-j} δ n`,
`0 ≤ j ≤ log₂(δ n)`.

Quantifiers. (i) As in the paper's statement, `Π` depends on `n` only: it is
introduced before `p, δ, s, ν, L, x`. The paper's proof constructs `Π` from
`δ` as well (TeX 1826-1832); see `README.md`. (ii) The conclusion is asserted
for every `Y` with the properties `IsSpv`, the paper having fixed an arbitrary
one. (iii) The paper's index `i` is `(i : ℕ) + 1`; `j` is a natural number. -/
def specialPermutationsWith (C₅₃ c₅₃ C₅₄ : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ Perms : Finset (Equiv.Perm (Fin n)), (Perms.card : ℝ) ≤ C₅₄ ^ n ∧
      ∀ p δ s ν L : ℝ, 0 < p → p ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 → -1 ≤ s → s ≤ 0 →
        0 < ν → ν ≤ 1 → 1 ≤ L →
      ∀ x ∈ Incomp n δ ν, ∀ Y : Fin n → ℤ, IsSpv C₅₃ c₅₃ p x L s Y →
        ∃ σ ∈ Perms,
          (∀ i : Fin n, (i : ℝ) + 1 ≤ δ * n →
            ν / threshold p x L - 1 < |(Y (σ i) : ℝ)|) ∧
          (∀ j : ℕ, (j : ℝ) ≤ Real.logb 2 (δ * n) →
            ∀ i : Fin n, (2 : ℝ) ^ (-(j : ℝ)) * δ * n < (i : ℝ) + 1 →
              |(Y (σ i) : ℝ)|
                ≤ (2 : ℝ) ^ (((j : ℝ) + 1) / 2) / (Real.sqrt δ * threshold p x L) + 1)

/-- **Lemma 5.4** (TeX 1810-1821): the universal constant exists. -/
def specialPermutations (C₅₃ c₅₃ : ℝ) : Prop :=
  ∃ C₅₄ : ℝ, 0 < C₅₄ ∧ specialPermutationsWith C₅₃ c₅₃ C₅₄

/-- **Corollary 5.5** (TeX 1887-1894), with the same constant `C₅₄` as in
Lemma 5.4, as the paper states. For `n ≥ 2` there is a set `Π` of permutations
with `|Π| ≤ C₅₄^n` such that for `p ∈ (0, 1/2]`, `δ ∈ [1/n, 1/2]`,
`s ∈ [-1, 0]`, `ν ∈ (0, 1]`, `L ≥ 1`, `T > 0` and `x ∈ Incomp_n(δ, ν)` with
`T/2 ≤ T_p(x, L) ≤ T` there is `σ ∈ Π` with
`(Y_{σ(i)}(p, x, L, s))_i ∈ 𝒜(n, δ, ν, T)`. The set `𝒜(n, δ, ν, T)` is `boxA`;
see its docstring for the range of `T`. -/
def permutationsCorollaryWith (C₅₃ c₅₃ C₅₄ : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ Perms : Finset (Equiv.Perm (Fin n)), (Perms.card : ℝ) ≤ C₅₄ ^ n ∧
      ∀ p δ s ν L T : ℝ, 0 < p → p ≤ 1 / 2 → 1 / (n : ℝ) ≤ δ → δ ≤ 1 / 2 → -1 ≤ s → s ≤ 0 →
        0 < ν → ν ≤ 1 → 1 ≤ L → 0 < T →
      ∀ x ∈ Incomp n δ ν, T / 2 ≤ threshold p x L → threshold p x L ≤ T →
      ∀ Y : Fin n → ℤ, IsSpv C₅₃ c₅₃ p x L s Y →
        ∃ σ ∈ Perms, ∀ i : Fin n, Y (σ i) ∈ boxA n δ ν T i

/-- **Lemma 5.6** (admissibility; TeX 1898-1906; the paper gives no proof).
For `δ ∈ (0, 1/2]`, `ν ∈ (0, 1]` there are `n₀ ≥ 1` and `K ≥ 1` depending on
`δ, ν` such that for `n ≥ n₀`, `T ∈ (0, ν/2]` and `N := ⌊ν/T⌋ - 1`, the set
`𝒜(n, δ, ν, T)` is `(N, n, K, δ)`-admissible. `N` is the natural number
`⌊ν/T⌋₊ - 1`; since `ν/T ≥ 2` there is no truncation. -/
def admissibilityOfA : Prop :=
  ∀ δ ν : ℝ, 0 < δ → δ ≤ 1 / 2 → 0 < ν → ν ≤ 1 →
    ∃ (n₀ : ℕ) (K : ℝ), 1 ≤ n₀ ∧ 1 ≤ K ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ T : ℝ, 0 < T → T ≤ ν / 2 →
        Admissible (⌊ν / T⌋₊ - 1) n K δ (boxA n δ ν T)

end

end Tikhomirov.Statements
