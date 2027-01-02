module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Tactic

@[expose] public section

/-! # The reduction theorem and its five lemmas

An `m × n` matrix with `m = n - j` has independent entries 0, 1 and -1, nearly fair. Its rank deficiency
comes from finitely many types of relation spaces up to an error of smaller base. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module Topology Matrix MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

variable {m n d N : ℕ}

/-- The values 0, 1 and -1 of an entry. -/
def letter : Fin 3 → ℝ := ![0, 1, -1]

/-- The law of an entry: zero with probability `ρ`, and signs with bias `δ`. -/
def entry (ρ δ : ℝ) : Fin 3 → ℝ := ![ρ, (1 - ρ) * (1/2 + δ), (1 - ρ) * (1/2 - δ)]

/-- The parameters of a law. -/
def IsLaw (ρ δ : ℝ) : Prop := 0 ≤ ρ ∧ ρ ≤ 1 ∧ |δ| ≤ 1/2

/-- An array of symbols for the entries of a matrix. -/
abbrev Draw (m n : ℕ) := Matrix (Fin m) (Fin n) (Fin 3)

def real (x : Draw m n) : Matrix (Fin m) (Fin n) ℝ := x.map letter

/-- The probability of an event when the entries are independent. -/
def pr (ρ δ : ℝ) (E : Set (Draw m n)) : ℝ :=
  ∑ x, if x ∈ E then ∏ i, ∏ j, entry ρ δ (x i j) else 0

/-- The laws allowed for `n` columns: `ρ_n` tends to zero and `n δ_n²` stays bounded. -/
structure Regime (ρ δ : ℕ → ℝ) : Prop where
  law : ∀ n, IsLaw (ρ n) (δ n)
  zero : Tendsto ρ atTop (𝓝 0)
  bias : ∃ T, ∀ n : ℕ, (n : ℝ) * δ n ^ 2 ≤ T

/-- The upper limit of `|z_n|^(1/n)`. It may be infinite. -/
def base (z : ℕ → ℝ) : ℝ≥0∞ := limsup (fun n => ‖z n‖ₑ ^ (1 / (n : ℝ))) atTop

/-- A space of relations between `m` rows. -/
abbrev Relations (m : ℕ) := Submodule ℝ (Fin m → ℝ)

def Satisfies (H : Relations m) (x : Fin m → ℝ) : Prop := ∀ u ∈ H, ∑ i, u i * x i = 0

/-- The probability that a random column satisfies all relations. At `ρ = δ = 0` this is the fair
mass `h(H)`. -/
def mass (ρ δ : ℝ) (H : Relations m) : ℝ :=
  ∑ y : Fin m → Fin 3, if Satisfies H fun i => letter (y i) then ∏ i, entry ρ δ (y i) else 0

/-- The spaces of dimension `d` with `h(H) > θ 2^(-d)`. -/
def listed (θ : ℝ) (m d : ℕ) : Set (Relations m) :=
  {H | finrank ℝ H = d ∧ θ * (1/2) ^ d < mass 0 0 H}

/-- The coordinates used by a relation in `H`. -/
def active (H : Relations m) : Finset (Fin m) := univ.filter fun i => ∃ u ∈ H, u i ≠ 0

/-- The rows of `E` span `H`, and the columns selected by `p` form the identity matrix. Up to the
order of the columns `E` is the matrix `[I ∣ -A]` of a pivot form `y = A x`. -/
structure Pivot (H : Relations m) (p : Fin d ↪ Fin m) (E : Matrix (Fin d) (Fin m) ℝ) : Prop where
  span : Submodule.span ℝ (Set.range E.row) = H
  one : E.submatrix id p = 1

/-- The number `2^(1-l) binom(l,(l-1)/2)` for odd `l`. -/
def single (l : ℕ) : ℝ := l.choose ((l - 1) / 2) / 2 ^ (l - 1)

/-- The largest atom of an entry. -/
def atom (ρ δ : ℝ) : ℝ := max ρ (max ((1 - ρ) * (1/2 + δ)) ((1 - ρ) * (1/2 - δ)))

/-- The variance of an entry. -/
def spread (ρ δ : ℝ) : ℝ :=
  ∑ a, entry ρ δ a * letter a ^ 2 - (∑ a, entry ρ δ a * letter a) ^ 2

/-- The Euclidean norm. -/
def norm₂ {ι : Type} [Fintype ι] (x : ι → ℝ) : ℝ := √(∑ i, x i ^ 2)

/-- The constant `D` serves in Lemma 2 for the probability `b`. Here `‖u‖` is the largest absolute
value of a coefficient. -/
def Scalar (b D : ℝ) : Prop :=
  1 ≤ D ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ)
    (X : Fin N → Ω → ℝ), (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1) 1) → (∀ i, 1/2 ≤ Var[X i; P]) →
    ∀ (u : Fin N → ℝ) (z r : ℝ), 0 < r → b < P.real {ω | |∑ i, u i * X i ω - z| ≤ r} →
      norm₂ u ≤ D * max r ‖u‖

/-- The probability `q_r(Q,z)` that `Q^T Y` lies within `r` of `z`, for a random vector `Y`. -/
def close (ρ δ r : ℝ) (Q : Matrix (Fin N) (Fin d) ℝ) (z : Fin d → ℝ) : ℝ :=
  ∑ y : Fin N → Fin 3, if norm₂ (Qᵀ *ᵥ (fun i => letter (y i)) - z) ≤ r then
    ∏ i, entry ρ δ (y i) else 0

/-- Distance at most `ν` from a vector on at most `α N` coordinates. -/
def Compressible (α ν : ℝ) (x : Fin N → ℝ) : Prop :=
  ∃ y : Fin N → ℝ, ((univ.filter fun i => y i ≠ 0).card : ℝ) ≤ α * N ∧ norm₂ (x - y) ≤ ν

/-- Every column of the frame is compressible. -/
def Thin (α ν : ℝ) (Q : Matrix (Fin N) (Fin d) ℝ) : Prop := ∀ k, Compressible α ν fun i => Q i k

/-- The reduction theorem. The constant `a` is 1 for `j ≥ 1` and 2 for square matrices with `d ≥ 2`. -/
theorem reduction_theorem {j d : ℕ} {a θ : ℝ}
    (hreg : 1 ≤ j ∧ 1 ≤ d ∧ a = 1 ∨ j = 0 ∧ 2 ≤ d ∧ a = 2) (hθ : 1/2 ≤ θ)
    {ρ δ : ℕ → ℝ} (h : Regime ρ δ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass (ρ n) (δ n) H ^ n) ≤ ENNReal.ofReal (θ * (1/2) ^ d) ∧
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d = n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass (ρ n) (δ n) H ^ n) ≤
      ENNReal.ofReal (θ * (1/2) ^ d) := by
  sorry

/-- The same errors for each base `c > θ 2^(-d)`, uniformly in the law. -/
theorem reduction_rate {j d : ℕ} {a θ c : ℝ}
    (hreg : 1 ≤ j ∧ 1 ≤ d ∧ a = 1 ∨ j = 0 ∧ 2 ≤ d ∧ a = 2) (hθ : 1/2 ≤ θ) (T : ℝ)
    (hc : θ * (1/2) ^ d < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n : ℝ) * δ ^ 2 ≤ T →
      |pr ρ δ {x : Draw (n - j) n | (real x).rank + d ≤ n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass ρ δ H ^ n| ≤ c ^ n ∧
      |pr ρ δ {x : Draw (n - j) n | (real x).rank + d = n - j} -
        a * ∑ᶠ H ∈ listed θ (n - j) d, mass ρ δ H ^ n| ≤ c ^ n := by
  sorry

/-- A space of dimension `d` has probability at most `p^d` for the largest atom `p`, and `h(H) ≤ 2^(-d)`. -/
theorem mass_bound (H : Relations m) (hd : finrank ℝ H = d) :
    (∀ ρ δ : ℝ, IsLaw ρ δ → mass ρ δ H ≤ atom ρ δ ^ d) ∧ mass 0 0 H ≤ (1/2) ^ d := by
  sorry

/-- Every space of relations has a pivot form. -/
theorem pivots (H : Relations m) (hd : finrank ℝ H = d) :
    ∃ (p : Fin d ↪ Fin m) (E : Matrix (Fin d) (Fin m) ℝ), Pivot H p E := by
  sorry

/-- Lemma 1, for every choice of pivots. The matrix `[I ∣ -A]` of a listed space is totally unimodular.
Each row of `A` has odd support of size at most seven. -/
theorem normalized {θ : ℝ} (hθ : 1/2 ≤ θ) {H : Relations m} (hH : H ∈ listed θ m d)
    {p : Fin d ↪ Fin m} {E : Matrix (Fin d) (Fin m) ℝ} (h : Pivot H p E) :
    E.IsTotallyUnimodular ∧ ∀ i, Odd (univ.filter fun j => j ∉ Set.range p ∧ E i j ≠ 0).card ∧
      (univ.filter fun j => j ∉ Set.range p ∧ E i j ≠ 0).card ≤ 7 := by
  sorry

/-- A listed space has at most `8d` active coordinates. -/
theorem active_bound {θ : ℝ} (hθ : 1/2 ≤ θ) {H : Relations m} (hH : H ∈ listed θ m d) :
    (active H).card ≤ 8 * d := by
  sorry

/-- Finitely many types. The spaces of one finite list, each on at most `8d` labels, give all listed
spaces for all `m`, by a placement of the labels and extension by zero. -/
theorem types {θ : ℝ} (hθ : 1/2 ≤ θ) (d : ℕ) :
    ∃ F : Finset (Σ s, Relations s), (∀ t ∈ F, t.1 ≤ 8 * d ∧ t.2 ∈ listed θ t.1 d) ∧
      ∀ (m : ℕ), ∀ H ∈ listed θ m d, ∃ t ∈ F, ∃ e : Fin t.1 ↪ Fin m,
        H = t.2.map (Function.ExtendByZero.linearMap ℝ ℝ e) := by
  sorry

/-- The probability that a signed sum of `l` fair signs is a sign, for odd `l`. It decreases. At
`l = 9` it is below one half. -/
theorem single_sign :
    (∀ l : ℕ, Odd l → ∀ c : Fin l → ℝ, (∀ i, c i = 1 ∨ c i = -1) →
      ((univ.filter fun x : Fin l → Bool => (∑ i, c i * if x i then 1 else -1) = 1 ∨
        (∑ i, c i * if x i then 1 else -1) = -1).card : ℝ) / 2 ^ l = single l) ∧
    (∀ l : ℕ, Odd l → single (l + 2) < single l) ∧ single 9 = 63 / 128 := by
  sorry

/-- Lemma 2. -/
theorem scalar_estimate {b : ℝ} (hb : 0 < b) : ∃ D, Scalar b D := by
  sorry

/-- The two conditions on the law in Lemma 3 hold for all large `n`. -/
theorem large_n {ρ δ : ℕ → ℝ} (h : Regime ρ δ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1/2 ≤ spread (ρ n) (δ n) ∧ (1/2) ^ (d + 1) < atom (ρ n) (δ n) ^ d := by
  sorry

/-- Lemma 3. The constant `D` is any one that serves in Lemma 2 for `b = 2^(-d-1)`. -/
theorem frame_bounds (d : ℕ) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ δ : ℝ, IsLaw ρ δ → 1/2 ≤ spread ρ δ →
    (1/2) ^ (d + 1) < atom ρ δ ^ d → ∀ (N : ℕ) (Q : Matrix (Fin N) (Fin d) ℝ), Qᵀ * Q = 1 →
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ z : Fin d → ℝ, close ρ δ r Q z ≤ atom ρ δ ^ d ∧
      ∀ D, Scalar ((1/2) ^ (d + 1)) D → (1/2) ^ (d + 1) < close ρ δ r Q z →
        ∃ S : Finset (Fin N), (S.card : ℝ) ≤ d / r ^ 2 ∧
          √(∑ i ∈ Sᶜ, ∑ k, Q i k ^ 2) ≤ √d * D * r := by
  sorry

/-- Lemma 4 for one kernel. The class `C` of frames is fixed before the matrix. The bound holds for
every such class and every law with `n δ² ≤ T`. -/
theorem one_kernel_bound (d : ℕ) (T : ℝ) {r p ε : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hε : 0 < ε) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≤ α₀, ∀ J : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, IsLaw ρ δ → (n : ℝ) * δ ^ 2 ≤ T →
      ∀ N M : ℕ, N ≤ n → n ≤ N + J → M ≤ n → n ≤ M + J →
      ∀ C : Set (Matrix (Fin N) (Fin d) ℝ), (∀ Q ∈ C, Qᵀ * Q = 1 ∧ close ρ δ r Q 0 ≤ p) →
        pr ρ δ {x : Draw N M | ∃ Q ∈ C, Qᵀ * real x = 0 ∧ Thin α ν Q} ≤ (p + ε) ^ n := by
  sorry

/-- Lemma 4 for both kernels of a square matrix. -/
theorem two_kernels_bound (d : ℕ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ν₀ : ℝ, 0 < w ∧ 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≤ α₀,
      ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w → (n : ℝ) * δ ^ 2 ≤ T →
        pr ρ δ {x : Draw n n | (∃ Q : Matrix (Fin n) (Fin d) ℝ,
            Qᵀ * Q = 1 ∧ Qᵀ * real x = 0 ∧ Thin α ν Q) ∧
          ∃ P : Matrix (Fin n) (Fin d) ℝ, Pᵀ * P = 1 ∧ real x * P = 0 ∧ Thin α ν P} ≤
          (((1/2) ^ d) ^ 2 + ε) ^ n := by
  sorry

/-- Lemma 5. The rows of `g` are prescribed. The bound does not depend on them. -/
theorem prescribed_rows (T : ℝ) {c : ℝ} (hc : 1/2 < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ ρ δ : ℝ, 0 ≤ ρ → ρ ≤ w →
      (n : ℝ) * δ ^ 2 ≤ T → ∀ m i : ℕ, n ≤ m + J → m + i ≤ n →
      ∀ g : Fin i → Fin n → ℝ, LinearIndependent ℝ g →
        pr ρ δ {x : Draw m n | ¬ LinearIndependent ℝ (Sum.elim (real x).row g)} ≤ c ^ n := by
  sorry

end FiniteMath.Verification.ExpansionTermsReduction
end
