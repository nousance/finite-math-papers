module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic

public import Review.ExpansionReduceProof.Rect

@[expose] public section

/-! # The reduction theorem step by step: the displayed costs and rectangular exclusion

The proofs are in `Review.ExpansionReduceProof`. They use Lemmas 2 to 5 of `Review.ExpansionTermsReduction`
and the kernel estimate, not the other proof of the reduction theorem. -/

noncomputable section
namespace FiniteMath.Verification.ExpansionReduceSteps

open Finset Filter Module Topology Matrix MeasureTheory ProbabilityTheory ExpansionTermsReduction
open scoped Classical ENNReal

variable {m n d N k l : ℕ} {ρ δ : ℕ → ℝ}

/-! ## Operator norm and counting costs -/

/-- The mean matrix has norm at most `2 √(T n)`. -/
theorem mean_norm {ρ δ T : ℝ} (h : IsLaw ρ δ) (hT : (n : ℝ) * δ ^ 2 ≤ T) (hm : m ≤ n) :
    NormLe (Matrix.of fun (_ : Fin m) (_ : Fin n) => mean ρ δ) (2 * √(T * n)) := by
  exact mean_form h hT hm

#print axioms mean_norm

/-- The two-sided tail of `u^T (M - E M) v` for unit vectors `u`, `v`. -/
theorem bilinear_tail {ρ δ t : ℝ} (h : IsLaw ρ δ) (ht : 0 ≤ t) {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : norm₂ u = 1) (hv : norm₂ v = 1) :
    pr ρ δ {x : Draw m n | t ≤ |∑ i, ∑ j, u i * (real x i j - mean ρ δ) * v j|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  exact bilinear h ht hu hv

#print axioms bilinear_tail

/-- Two nets of mesh `1/4` on the unit spheres. They have at most `81^n` pairs and bound the norm by
twice the maximum. -/
theorem quarter_nets (hm : m ≤ n) : ∃ (U : Finset (Fin m → ℝ)) (V : Finset (Fin n → ℝ)),
    (∀ u ∈ U, norm₂ u = 1) ∧ (∀ v ∈ V, norm₂ v = 1) ∧
    (∀ x, norm₂ x = 1 → ∃ u ∈ U, norm₂ (x - u) ≤ 1/4) ∧
    (∀ x, norm₂ x = 1 → ∃ v ∈ V, norm₂ (x - v) ≤ 1/4) ∧ U.card * V.card ≤ 81 ^ n ∧
    ∀ (A : Matrix (Fin m) (Fin n) ℝ) (B : ℝ), 0 ≤ B →
      (∀ u ∈ U, ∀ v ∈ V, |∑ i, ∑ j, u i * A i j * v j| ≤ B) → NormLe A (2 * B) := by
  exact nets hm

#print axioms quarter_nets

/-- The cost of a large operator norm. -/
theorem norm_cost {ρ δ T K : ℝ} (h : IsLaw ρ δ) (hT : (n : ℝ) * δ ^ 2 ≤ T) (hK : 2 * √T < K)
    (hm : m ≤ n) :
    pr ρ δ {x : Draw m n | ¬ NormLe (real x) (K * √n)} ≤
      2 * 81 ^ n * Real.exp (-(K - 2 * √T) ^ 2 * n / 8) := by
  exact norm_large h hT hK hm

#print axioms norm_cost

/-- A large constant `K` makes this cost smaller than any prescribed base. -/
theorem norm_any_base (T : ℝ) {z : ℝ} (hz : 0 < z) : ∃ K, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m ≤ n,
    ∀ ρ δ : ℝ, IsLaw ρ δ → (n : ℝ) * δ ^ 2 ≤ T →
      pr ρ δ {x : Draw m n | ¬ NormLe (real x) (K * √n)} ≤ z ^ n := by
  exact norm_choice T hz

#print axioms norm_any_base

/-- The sum of the first binomial coefficients. -/
theorem binomial_sum {t : ℝ} (ht : 0 < t) (ht' : t < 1/2) (n : ℕ) :
    ∑ l ∈ range (⌊t * n⌋₊ + 1), (n.choose l : ℝ) ≤ Real.exp (n * entropy t) := by
  exact choose_sum ht ht' n

#print axioms binomial_sum

/-- At most `t n` failures in `N ≤ n` independent tests of success probability at most `p`. -/
theorem few_failures {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Fin N → Set Ω} (hi : iIndepSet A P) {p t : ℝ} (hp : 0 < p)
    (hp' : p < 1) (hAp : ∀ i, P.real (A i) ≤ p) (ht : 0 < t) (ht' : t < 1/2) (hN : N ≤ n) :
    P.real {ω | ((univ.filter fun i => ω ∉ A i).card : ℝ) ≤ t * n} ≤
        ∑ l ∈ range (⌊t * n⌋₊ + 1), (N.choose l : ℝ) * p ^ (N - l) ∧
      ∑ l ∈ range (⌊t * n⌋₊ + 1), (N.choose l : ℝ) * p ^ (N - l) ≤
        Real.exp (n * entropy t) * p ^ ((N : ℝ) - t * n) := by
  refine ⟨?_, failures_sum hp hp' ht ht' hN⟩
  have h1 : {ω | ((univ.filter fun i => ω ∉ A i).card : ℝ) ≤ t * n} =
      {ω | (univ.filter fun i => ω ∉ A i).card ≤ ⌊t * n⌋₊} := by
    ext ω
    exact (Nat.le_floor_iff (show (0 : ℝ) ≤ t * n by positivity)).symm
  rw [h1]
  exact failures_union P hi hp.le hAp _

#print axioms few_failures

/-! ## The rule for adaptive choices -/

/-- The first `k` rows are exposed, and `u` is chosen from them. The other `l` rows are fresh. -/
theorem adaptive (ρ δ : ℝ) (A : Set (Draw k n)) (u : Draw k n → Fin n → ℝ) :
    pr ρ δ {x : Draw (k + l) n | x.submatrix (Fin.castAdd l) id ∈ A ∧
        ∀ i, ∑ j, u (x.submatrix (Fin.castAdd l) id) j * real x (Fin.natAdd k i) j = 0} =
      ∑ w : Draw k n, if w ∈ A then
        (∏ i, ∏ j, entry ρ δ (w i j)) * rowAtom ρ δ (u w) 0 ^ l else 0 := by
  exact adaptive_rule ρ δ A u

#print axioms adaptive

/-! ## An incompressible left normal -/

/-- The rank event with an incompressible unit vector in the left kernel. -/
theorem left_normal (h : Regime ρ δ) (j d : ℕ) {α ν : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2) (hν : 0 < ν)
    (hν' : ν ≤ 1) :
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j ∧
      ∃ u, norm₂ u = 1 ∧ ¬ Compressible α ν u ∧ u ᵥ* real x = 0}) ≤
        ENNReal.ofReal ((1/2) ^ (j + d)) := by
  exact (left_normal_rate h j d hα hα' hν hν').base (by positivity) fun n => pr_nonneg (h.law n) _

#print axioms left_normal

/-! ## A bounded set of rows -/

/-- A head with at least `d` relations but without a listed left witness, summed over all heads of at
most `s` rows. -/
theorem low_head (h : Regime ρ δ) (j d s : ℕ) {θ : ℝ} (hθ : 1/2 ≤ θ) :
    base (fun n => ∑ S : Finset (Fin (n - j)), if S.card ≤ s then
      pr (ρ n) (δ n) {x : Draw (n - j) n | headRank S (real x) + d ≤ S.card ∧
        ¬ HasListed θ d (real x)} else 0) ≤ ENNReal.ofReal (θ * (1/2) ^ d) := by
  refine (low_head_rate h j d s (by linarith)).base (mul_nonneg (by linarith) (by positivity)) fun n => ?_
  refine sum_nonneg fun S _ => ?_
  split
  · exact pr_nonneg (h.law n) _
  · exact le_rfl

#print axioms low_head

/-- A head with fewer than `d` relations. Conditional on every such head the rank event has base at
most `1/2`. So an event visible from the head loses a factor of this base. -/
theorem high_head (h : Regime ρ δ) (j d s : ℕ) {c : ℝ} (hc : 1/2 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Fin (n - j)), S.card ≤ s →
      ∀ E : Set (Draw (n - j) n), Visible S E →
        pr (ρ n) (δ n) {x | x ∈ E ∧ (real x).rank + d ≤ n - j ∧ S.card < headRank S (real x) + d} ≤
          c ^ n * pr (ρ n) (δ n) E := by
  exact high_head_rate h j s hc

#print axioms high_head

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
  exact head_frame hQ hM hτ hS hK

#print axioms to_head

/-- Frobenius nets of the frames on `S`. Their size depends on `|S|`, `d` and `u` only. -/
theorem frame_net (s d : ℕ) {u : ℝ} (hu : 0 < u) : ∃ L : ℕ, ∀ (m : ℕ) (S : Finset (Fin m)),
    S.card ≤ s → ∃ F : Finset (Matrix (Fin m) (Fin d) ℝ), F.card ≤ L ∧
      (∀ P ∈ F, Pᵀ * P = 1 ∧ ∀ i ∉ S, P i = 0) ∧
      ∀ P : Matrix (Fin m) (Fin d) ℝ, Pᵀ * P = 1 → (∀ i ∉ S, P i = 0) →
        ∃ P' ∈ F, normF univ (P - P') ≤ u := by
  exact net_exists s d hu

#print axioms frame_net

/-- A nearby net point has small products as well. -/
theorem net_point {M : Matrix (Fin m) (Fin n) ℝ} {P P' : Matrix (Fin m) (Fin d) ℝ} {τ u K : ℝ}
    (hK : NormLe M (K * √n)) (hP : normF univ (Pᵀ * M) ≤ 2 * τ * K * √n)
    (hu : normF univ (P - P') ≤ u) : normF univ (P'ᵀ * M) ≤ (2 * τ + u) * K * √n := by
  exact near_point hK hP hu

#print axioms net_point

/-- The test on a bounded number of net points. Here `t` stands for `2 τ + u`. It is chosen before the
number `L` of net points. -/
theorem head_test (h : Regime ρ δ) (j d : ℕ) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ F : Finset (Matrix (Fin (n - j)) (Fin d) ℝ),
      F.card ≤ L → (∀ P ∈ F, Pᵀ * P = 1) →
        pr (ρ n) (δ n) {x : Draw (n - j) n | ∃ P ∈ F, normF univ (Pᵀ * real x) ≤ t * K * √n} ≤
          ((1/2) ^ d + ε) ^ n := by
  exact net_test h j d hK hε

#print axioms head_test

/-- The rank event with a frame concentrated on at most `s` rows and without a listed left witness, on
the good norm event. The tolerance `τ` is chosen before `s`. -/
theorem near_frames (h : Regime ρ δ) (j d : ℕ) {θ K c : ℝ} (hθ : 1/2 ≤ θ) (hK : 0 < K)
    (hc : θ * (1/2) ^ d < c) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ≤ τ₀, ∀ s : ℕ, ∀ᶠ n : ℕ in atTop,
      pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j ∧ ¬ HasListed θ d (real x) ∧
        NormLe (real x) (K * √n) ∧ ∃ Q : Matrix (Fin (n - j)) (Fin d) ℝ, Qᵀ * Q = 1 ∧
          Qᵀ * real x = 0 ∧ ∃ S : Finset (Fin (n - j)), S.card ≤ s ∧ normF Sᶜ Q ≤ τ} ≤ c ^ n := by
  exact near_rate h j d hθ hK hc

#print axioms near_frames

/-- The other frames with compressible columns. The size limit `s` is chosen before `ν` and `α`. -/
theorem far_frames (h : Regime ρ δ) (j d : ℕ) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ (s : ℕ) (ν₀ : ℝ), 0 < ν₀ ∧ ∀ ν, 0 < ν → ν ≤ ν₀ → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ≤ α₀,
      ∀ᶠ n : ℕ in atTop, pr (ρ n) (δ n) {x : Draw (n - j) n |
        ∃ Q : Matrix (Fin (n - j)) (Fin d) ℝ, Qᵀ * Q = 1 ∧ Qᵀ * real x = 0 ∧ Thin α ν Q ∧
          ∀ S : Finset (Fin (n - j)), S.card ≤ s → τ < normF Sᶜ Q} ≤ ((1/2) ^ (d + 1) + ε) ^ n := by
  exact far h j d hτ hε

#print axioms far_frames

/-! ## The residual bound -/

/-- Rectangular exclusion: the rank event without a listed left witness, for `m = n - j` and `j ≥ 1`. -/
theorem rectangular_residual (h : Regime ρ δ) {j : ℕ} (hj : 1 ≤ j) (d : ℕ) {θ : ℝ}
    (hθ : 1/2 ≤ θ) :
    base (fun n => pr (ρ n) (δ n) {x : Draw (n - j) n | (real x).rank + d ≤ n - j ∧
      ¬ HasListed θ d (real x)}) ≤ ENNReal.ofReal (θ * (1/2) ^ d) := by
  exact (rect_rate h hj d hθ).base (mul_nonneg (by linarith) (by positivity)) fun n =>
    pr_nonneg (h.law n) _

#print axioms rectangular_residual

end FiniteMath.Verification.ExpansionReduceSteps
end
