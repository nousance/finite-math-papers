module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic

@[expose] public section

/-! # The reduction theorem step by step: the displayed costs and rectangular exclusion

`Review.ExpansionTermsReduction` states the reduction theorem and its five lemmas. This file states the
steps of the written proof between Lemma 5 and the residual bound for `m = n - j` rows with `j ≥ 1`. The
definitions of that file are repeated under their own names. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionTermsReduction

open Finset Filter Module Topology Matrix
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

/-- The Euclidean norm. -/
def norm₂ {ι : Type} [Fintype ι] (x : ι → ℝ) : ℝ := √(∑ i, x i ^ 2)

/-- Distance at most `ν` from a vector on at most `α N` coordinates. -/
def Compressible (α ν : ℝ) (x : Fin N → ℝ) : Prop :=
  ∃ y : Fin N → ℝ, ((univ.filter fun i => y i ≠ 0).card : ℝ) ≤ α * N ∧ norm₂ (x - y) ≤ ν

/-- Every column of the frame is compressible. -/
def Thin (α ν : ℝ) (Q : Matrix (Fin N) (Fin d) ℝ) : Prop := ∀ k, Compressible α ν fun i => Q i k

end FiniteMath.Verification.ExpansionTermsReduction

namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix MeasureTheory ProbabilityTheory ExpansionTermsReduction
open scoped Classical ENNReal

variable {m n d N k l : ℕ} {ρ δ : ℕ → ℝ}

/-- The mean of an entry. -/
def mean (ρ δ : ℝ) : ℝ := ∑ a, entry ρ δ a * letter a

/-- The operator norm of `A` is at most `K`. -/
def NormLe (A : Matrix (Fin m) (Fin n) ℝ) (K : ℝ) : Prop := ∀ v, norm₂ (A *ᵥ v) ≤ K * norm₂ v

/-- The Frobenius norm of the rows of `A` in `S`. -/
def normF (S : Finset (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := √(∑ i ∈ S, ∑ j, A i j ^ 2)

/-- The entropy `H(u)` with natural logarithms. -/
def entropy (u : ℝ) : ℝ := -u * Real.log u - (1 - u) * Real.log (1 - u)

/-- The probability that `⟨v, Y⟩ = z` for a random row `Y`. -/
def rowAtom (ρ δ : ℝ) (v : Fin n → ℝ) (z : ℝ) : ℝ :=
  ∑ y : Fin n → Fin 3, if ∑ i, v i * letter (y i) = z then ∏ i, entry ρ δ (y i) else 0

/-- Every column of `A` satisfies the relations in `H`: the space `H` is a left witness. -/
def Witness (H : Relations m) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ j, Satisfies H fun i => A i j

/-- Some listed space of dimension `d` is a left witness. -/
def HasListed (θ : ℝ) (d : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ H ∈ listed θ m d, Witness H A

/-- The rank of the head `M_S`, the rows of `A` in `S`. -/
def headRank (S : Finset (Fin m)) (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  (A.submatrix (fun i : S => (i : Fin m)) id).rank

/-- The event `E` is visible from the rows in `S`. -/
def Visible (S : Finset (Fin m)) (E : Set (Draw m n)) : Prop :=
  ∀ x y : Draw m n, (∀ i ∈ S, x i = y i) → (x ∈ E ↔ y ∈ E)

/-! ## Operator norm and counting costs -/

/-- The mean matrix has norm at most `2 √(T n)`. -/
theorem mean_norm {ρ δ T : ℝ} (h : IsLaw ρ δ) (hT : (n : ℝ) * δ ^ 2 ≤ T) (hm : m ≤ n) :
    NormLe (Matrix.of fun (_ : Fin m) (_ : Fin n) => mean ρ δ) (2 * √(T * n)) := by
  sorry

/-- The two-sided tail of `u^T (M - E M) v` for unit vectors `u`, `v`. -/
theorem bilinear_tail {ρ δ t : ℝ} (h : IsLaw ρ δ) (ht : 0 ≤ t) {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : norm₂ u = 1) (hv : norm₂ v = 1) :
    pr ρ δ {x : Draw m n | t ≤ |∑ i, ∑ j, u i * (real x i j - mean ρ δ) * v j|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  sorry

/-- Two nets of mesh `1/4` on the unit spheres. They have at most `81^n` pairs and bound the norm by
twice the maximum. -/
theorem quarter_nets (hm : m ≤ n) : ∃ (U : Finset (Fin m → ℝ)) (V : Finset (Fin n → ℝ)),
    (∀ u ∈ U, norm₂ u = 1) ∧ (∀ v ∈ V, norm₂ v = 1) ∧
    (∀ x, norm₂ x = 1 → ∃ u ∈ U, norm₂ (x - u) ≤ 1/4) ∧
    (∀ x, norm₂ x = 1 → ∃ v ∈ V, norm₂ (x - v) ≤ 1/4) ∧ U.card * V.card ≤ 81 ^ n ∧
    ∀ (A : Matrix (Fin m) (Fin n) ℝ) (B : ℝ), 0 ≤ B →
      (∀ u ∈ U, ∀ v ∈ V, |∑ i, ∑ j, u i * A i j * v j| ≤ B) → NormLe A (2 * B) := by
  sorry

/-- The cost of a large operator norm. -/
theorem norm_cost {ρ δ T K : ℝ} (h : IsLaw ρ δ) (hT : (n : ℝ) * δ ^ 2 ≤ T) (hK : 2 * √T < K)
    (hm : m ≤ n) :
    pr ρ δ {x : Draw m n | ¬ NormLe (real x) (K * √n)} ≤
      2 * 81 ^ n * Real.exp (-(K - 2 * √T) ^ 2 * n / 8) := by
  sorry

/-- A large constant `K` makes this cost smaller than any prescribed base. -/
theorem norm_any_base (T : ℝ) {z : ℝ} (hz : 0 < z) : ∃ K, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m ≤ n,
    ∀ ρ δ : ℝ, IsLaw ρ δ → (n : ℝ) * δ ^ 2 ≤ T →
      pr ρ δ {x : Draw m n | ¬ NormLe (real x) (K * √n)} ≤ z ^ n := by
  sorry

/-- The sum of the first binomial coefficients. -/
theorem binomial_sum {t : ℝ} (ht : 0 < t) (ht' : t < 1/2) (n : ℕ) :
    ∑ l ∈ range (⌊t * n⌋₊ + 1), (n.choose l : ℝ) ≤ Real.exp (n * entropy t) := by
  sorry

/-- At most `t n` failures in `N ≤ n` independent tests of success probability at most `p`. -/
theorem few_failures {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Fin N → Set Ω} (hi : iIndepSet A P) {p t : ℝ} (hp : 0 < p)
    (hp' : p < 1) (hAp : ∀ i, P.real (A i) ≤ p) (ht : 0 < t) (ht' : t < 1/2) (hN : N ≤ n) :
    P.real {ω | ((univ.filter fun i => ω ∉ A i).card : ℝ) ≤ t * n} ≤
        ∑ l ∈ range (⌊t * n⌋₊ + 1), (N.choose l : ℝ) * p ^ (N - l) ∧
      ∑ l ∈ range (⌊t * n⌋₊ + 1), (N.choose l : ℝ) * p ^ (N - l) ≤
        Real.exp (n * entropy t) * p ^ ((N : ℝ) - t * n) := by
  sorry

/-! ## The rule for adaptive choices -/

/-- The first `k` rows are exposed, and `u` is chosen from them. The other `l` rows are fresh. -/
theorem adaptive (ρ δ : ℝ) (A : Set (Draw k n)) (u : Draw k n → Fin n → ℝ) :
    pr ρ δ {x : Draw (k + l) n | x.submatrix (Fin.castAdd l) id ∈ A ∧
        ∀ i, ∑ j, u (x.submatrix (Fin.castAdd l) id) j * real x (Fin.natAdd k i) j = 0} =
      ∑ w : Draw k n, if w ∈ A then
        (∏ i, ∏ j, entry ρ δ (w i j)) * rowAtom ρ δ (u w) 0 ^ l else 0 := by
  sorry

/-! ## An incompressible left normal -/

/-- The rank event with an incompressible unit vector in the left kernel. -/
theorem left_normal (h : Regime ρ δ) (j d : ℕ) {α ν : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2) (hν : 0 < ν)
    (hν' : ν ≤ 1) :
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j ∧
      ∃ u, norm₂ u = 1 ∧ ¬ Compressible α ν u ∧ u ᵥ* real x = 0}) ≤
        ENNReal.ofReal ((1/2) ^ (j + d)) := by
  sorry

/-! ## A bounded set of rows -/

/-- A head with at least `d` relations but without a listed left witness, summed over all heads of at
most `s` rows. -/
theorem low_head (h : Regime ρ δ) (j d s : ℕ) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    base (fun n => ∑ S : Finset (Fin (n - j)), if S.card ≤ s then
      pr (ρ n) (δ n) {x : Draw (n - j) n | headRank S (real x) + d ≤ S.card ∧
        ¬ HasListed θ d (real x)} else 0) ≤ ENNReal.ofReal (θ * (1/2) ^ d) := by
  sorry

/-- A head with fewer than `d` relations. Conditional on every such head the rank event has base at
most `1/2`. So an event visible from the head loses a factor of this base. -/
theorem high_head (h : Regime ρ δ) (j d s : ℕ) {c : ℝ} (hc : 1/2 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Fin (n - j)), S.card ≤ s →
      ∀ E : Set (Draw (n - j) n), Visible S E →
        pr (ρ n) (δ n) {x | x ∈ E ∧ (real x).rank + d ≤ n - j ∧ S.card < headRank S (real x) + d} ≤
          c ^ n * pr (ρ n) (δ n) E := by
  sorry

/-! ## From approximate structure to a bounded head -/

/-- A frame in the left kernel that is concentrated on `S` gives a frame `P` on `S` with small
products. -/
theorem to_head {M : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin m) (Fin d) ℝ} (hQ : Qᵀ * Q = 1)
    (hM : Qᵀ * M = 0) {S : Finset (Fin m)} {τ K : ℝ} (hτ : τ < 1/2) (hS : normF Sᶜ Q ≤ τ)
    (hK : NormLe M (K * √n)) :
    d ≤ S.card ∧ (∀ w, √(1 - τ ^ 2) * norm₂ w ≤ √(∑ i ∈ S, (Q *ᵥ w) i ^ 2)) ∧
      ∃ P : Matrix (Fin m) (Fin d) ℝ, Pᵀ * P = 1 ∧ (∀ i ∉ S, P i = 0) ∧
        normF univ (Pᵀ * M) ≤ 2 * normF univ (Qᵀ * Matrix.of fun i j => if i ∈ S then 0 else M i j) ∧
        normF univ (Pᵀ * M) ≤ 2 * τ * K * √n := by
  sorry

/-- Frobenius nets of the frames on `S`. Their size depends on `|S|`, `d` and `u` only. -/
theorem frame_net (s d : ℕ) {u : ℝ} (hu : 0 < u) : ∃ L : ℕ, ∀ (m : ℕ) (S : Finset (Fin m)),
    S.card ≤ s → ∃ F : Finset (Matrix (Fin m) (Fin d) ℝ), F.card ≤ L ∧
      (∀ P ∈ F, Pᵀ * P = 1 ∧ ∀ i ∉ S, P i = 0) ∧
      ∀ P : Matrix (Fin m) (Fin d) ℝ, Pᵀ * P = 1 → (∀ i ∉ S, P i = 0) →
        ∃ P' ∈ F, normF univ (P - P') ≤ u := by
  sorry

/-- A nearby net point has small products as well. -/
theorem net_point {M : Matrix (Fin m) (Fin n) ℝ} {P P' : Matrix (Fin m) (Fin d) ℝ} {τ u K : ℝ}
    (hK : NormLe M (K * √n)) (hP : normF univ (Pᵀ * M) ≤ 2 * τ * K * √n)
    (hu : normF univ (P - P') ≤ u) : normF univ (P'ᵀ * M) ≤ (2 * τ + u) * K * √n := by
  sorry

/-- The test on a bounded number of net points. Here `t` stands for `2 τ + u`. It is chosen before the
number `L` of net points. -/
theorem head_test (h : Regime ρ δ) (j d : ℕ) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ F : Finset (Matrix (Fin (n - j)) (Fin d) ℝ),
      F.card ≤ L → (∀ P ∈ F, Pᵀ * P = 1) →
        pr (ρ n) (δ n) {x : Draw (n - j) n | ∃ P ∈ F, normF univ (Pᵀ * real x) ≤ t * K * √n} ≤
          ((1/2) ^ d + ε) ^ n := by
  sorry

/-- The rank event with a frame concentrated on at most `s` rows and without a listed left witness, on
the good norm event. The tolerance `τ` is chosen before `s`. -/
theorem near_frames (h : Regime ρ δ) (j d : ℕ) {θ K c : ℝ} (hθ : 1/2 ≤ θ) (hK : 0 < K)
    (hc : θ * (1/2) ^ d < c) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≤ τ₀, ∀ s : ℕ, ∀ᶠ n : ℕ in atTop,
      pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j ∧ ¬ HasListed θ d (real x) ∧
        NormLe (real x) (K * √n) ∧ ∃ Q : Matrix (Fin (n - j)) (Fin d) ℝ, Qᵀ * Q = 1 ∧
          Qᵀ * real x = 0 ∧ ∃ S : Finset (Fin (n - j)), S.card ≤ s ∧ normF Sᶜ Q ≤ τ} ≤ c ^ n := by
  sorry

/-- The other frames with compressible columns. The size limit `s` is chosen before `ν` and `α`. -/
theorem far_frames (h : Regime ρ δ) (j d : ℕ) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (s : ℕ) (ν₀ : ℝ), 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≤ α₀,
      ∀ᶠ n : ℕ in atTop, pr (ρ n) (δ n) {x : Draw (n - j) n |
        ∃ Q : Matrix (Fin (n - j)) (Fin d) ℝ, Qᵀ * Q = 1 ∧ Qᵀ * real x = 0 ∧ Thin α ν Q ∧
          ∀ S : Finset (Fin (n - j)), S.card ≤ s → τ < normF Sᶜ Q} ≤ ((1/2) ^ (d + 1) + ε) ^ n := by
  sorry

/-! ## The residual bound -/

/-- Rectangular exclusion: the rank event without a listed left witness, for `m = n - j` and `j ≥ 1`. -/
theorem rectangular_residual (h : Regime ρ δ) {j : ℕ} (hj : 1 ≤ j) (d : ℕ) {θ : ℝ}
    (hθ : 1/2 ≤ θ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j ∧
      ¬ HasListed θ d (real x)}) ≤ ENNReal.ofReal (θ * (1/2) ^ d) := by
  sorry

end FiniteMath.Verification.ExpansionReduceSteps
end
