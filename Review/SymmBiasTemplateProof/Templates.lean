module

public import Review.SymmBiasTemplateProof.Weights
public import Review.SymmBiasTemplateProof.Crossing

@[expose] public section

/-! # Proposition 8.2 -/

noncomputable section
namespace FiniteMath.SymmBias
open Finset
open scoped Classical

/-- `I` is the smallest negative logarithm of the probability of the first event, with
`a = t - h`, over `1 ≤ h ≤ t`. -/
def IsTw (p : ℝ) (n t : ℕ) (I : ℝ) : Prop :=
  (∃ h : ℕ, 1 ≤ h ∧ h ≤ t ∧ -Real.logb 2 (prob (bits n p) (twEvent n (t-h) h)) = I) ∧
    ∀ h : ℕ, 1 ≤ h → h ≤ t → I ≤ -Real.logb 2 (prob (bits n p) (twEvent n (t-h) h))

/-- The same for the second event, with `a = ⌊(t-h)/2⌋`. -/
def IsInd (p : ℝ) (n t : ℕ) (I : ℝ) : Prop :=
  (∃ h : ℕ, 1 ≤ h ∧ h ≤ t ∧ -Real.logb 2 (prob (bits n p) (indEvent n ((t-h)/2) h)) = I) ∧
    ∀ h : ℕ, 1 ≤ h → h ≤ t → I ≤ -Real.logb 2 (prob (bits n p) (indEvent n ((t-h)/2) h))

/-- `c_p`, with `L = log₂ (1/p)` and `D = log₂ (p/(1-p))`. -/
def cp (p : ℝ) : ℝ :=
  2*((3/5:ℝ)^(3/2:ℝ) - 1/5*√(8/5)) * √(Real.logb 2 (p/(1-p)) / Real.logb 2 (1/p))

theorem rank_forced (n t h : ℕ) (h1 : 1 ≤ h) (h2 : h ≤ t) (ω : Fin n → Fin n → Bool) :
    (twEvent n (t-h) h ω → (hollow ω).rank ≤ t) ∧
      (indEvent n ((t-h)/2) h ω → (hollow ω).rank ≤ t) := by
  constructor
  · intro h
    have := tw_rank h1 h; omega
  · intro h
    have := ind_rank h1 h; omega

theorem logs {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) :
    0 < Real.logb 2 (1/p) ∧ 0 < Real.logb 2 (p/(1-p)) := by
  constructor
  · exact Real.logb_pos one_lt_two (by rw [lt_div_iff₀ (by linarith)]; linarith)
  · exact Real.logb_pos one_lt_two (by rw [lt_div_iff₀ (by linarith)]; linarith)

theorem tw_min {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {n t : ℕ} (htn : t ≤ n) {I : ℝ}
    (h : IsTw p n t I) : IsMin (twCost (Real.logb 2 (1/p)) (Real.logb 2 (p/(1-p))) n t) t I := by
  have e : ∀ h : ℕ, 1 ≤ h → h ≤ t → -Real.logb 2 (prob (bits n p) (twEvent n (t-h) h)) =
      twCost (Real.logb 2 (1/p)) (Real.logb 2 (p/(1-p))) n t h := fun h h1 h2 =>
    (tw_prob (by omega) h1 (by linarith) hp1).2
  obtain ⟨⟨k, h1, h2, h3⟩, h4⟩ := h
  exact ⟨⟨k, h1, h2, (e k h1 h2).symm.trans h3⟩, fun k h1 h2 => (h4 k h1 h2).trans (e k h1 h2).le⟩

theorem ind_min {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1) {n t : ℕ} (htn : t ≤ n) {I : ℝ}
    (h : IsInd p n t I) : IsMin (indCost (Real.logb 2 (1/p)) (Real.logb 2 (p/(1-p))) n t) t I := by
  have e : ∀ h : ℕ, 1 ≤ h → h ≤ t → -Real.logb 2 (prob (bits n p) (indEvent n ((t-h)/2) h)) =
      indCost (Real.logb 2 (1/p)) (Real.logb 2 (p/(1-p))) n t h := fun h h1 h2 =>
    (ind_prob (by omega) h1 (by linarith) hp1).2
  obtain ⟨⟨k, h1, h2, h3⟩, h4⟩ := h
  exact ⟨⟨k, h1, h2, (e k h1 h2).symm.trans h3⟩, fun k h1 h2 => (h4 k h1 h2).trans (e k h1 h2).le⟩

theorem pow_half {x : ℝ} (hx : 0 < x) : x^(3/2:ℝ) = x*√x := by
  rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

theorem near {n t : ℕ} (hn : 1 ≤ n) (h : |(t:ℝ)/n - 4/5| ≤ 1/5) : 1 ≤ t ∧ t ≤ n ∧ n ≤ 2*t := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have r1 : 3/5*(n:ℝ) ≤ t := by rw [← le_div_iff₀ n0]; linarith
  have r2 : (t:ℝ) ≤ n := by rw [← div_le_one n0]; linarith
  refine ⟨?_, by exact_mod_cast r2, ?_⟩
  · have : (0:ℝ) < t := by linarith
    exact_mod_cast this
  · have : (n:ℝ) ≤ 2*t := by linarith
    exact_mod_cast this

theorem optimised_costs (p : ℝ) (hp : 1/2 < p) (hp1 : p < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, ∀ (n t : ℕ) (I J : ℝ), 1 ≤ n → |(t:ℝ)/n - 4/5| ≤ δ →
      IsTw p n t I → IsInd p n t J →
      |I - (Real.logb 2 (1/p) * (n*(n-1)/2 - (t:ℝ)^2/2) + (n:ℝ)^(3/2:ℝ) * (1-(t:ℝ)/n) *
        √(2 * Real.logb 2 (1/p) * (t/n) * Real.logb 2 (p/(1-p))))| ≤ K*n ∧
      |J - (Real.logb 2 (1/p) * (n*(n-1)/2 - n*t/2 + (t:ℝ)^2/8) + (n:ℝ)^(3/2:ℝ) *
        (1-(t:ℝ)/n/2)^(3/2:ℝ) * √(Real.logb 2 (1/p) * Real.logb 2 (p/(1-p))))| ≤ K*n := by
  obtain ⟨L0, D0⟩ := logs hp hp1
  obtain ⟨K₁, k1, h1⟩ := tw_optimum L0 D0
  obtain ⟨K₂, k2, h2⟩ := ind_optimum L0 D0
  refine ⟨1/5, by norm_num, K₁+K₂, fun n t I J hn hd hI hJ => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨t1, tn, nt⟩ := near hn hd
  have a := h1 n t I t1 tn nt (tw_min hp hp1 tn hI)
  have b := h2 n t J t1 tn nt (ind_min hp hp1 tn hJ)
  have s : 0 < 1-(t:ℝ)/n/2 := by linarith [(abs_le.1 hd).2]
  have w1 : 0 ≤ K₁*n := by positivity
  have w2 : 0 ≤ K₂*n := by positivity
  rw [pow_half n0, pow_half s]
  constructor
  · refine le_trans (le_of_eq ?_) (a.trans (by linarith))
    congr 1; ring
  · refine le_trans (le_of_eq ?_) (b.trans (by linarith))
    congr 1; ring

theorem range_of {n t : ℕ} {u : ℝ} {U : ℝ} (hn : 1 ≤ n) (hU : (5*U)^2 ≤ n) (hu : |u| ≤ U)
    (ht : (t:ℝ) = 4*n/5 - u*√n) : t ≤ n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 n0
  have ss : √(n:ℝ)*√n = n := Real.mul_self_sqrt n0.le
  have hs : 5*U ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le hU
  have : -(U*√n) ≤ u*√n := by nlinarith [neg_abs_le u]
  have : (t:ℝ) ≤ n := by nlinarith
  exact_mod_cast this

theorem displacement (p : ℝ) (hp : 1/2 < p) (hp1 : p < 1) (U : ℝ) : ∃ K : ℝ, ∃ n₀ : ℕ,
    ∀ (n t : ℕ) (u I J : ℝ), n₀ ≤ n → |u| ≤ U → (t:ℝ) = 4*n/5 - u*√n →
      IsTw p n t I → IsInd p n t J →
      |I - J - Real.logb 2 (1/p) / 2 * (n:ℝ)^(3/2:ℝ) * (u - cp p)| ≤ K*n := by
  obtain ⟨L0, D0⟩ := logs hp hp1
  obtain ⟨K, n₀, h⟩ := bounded_shift L0 D0 U
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((5*U)^2)
  refine ⟨K, max n₀ (n₁+1), fun n t u I J hn hu ht hI hJ => ?_⟩
  have a1 : n₀ ≤ n := (le_max_left _ _).trans hn
  have a2 : n₁+1 ≤ n := (le_max_right _ _).trans hn
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have tn := range_of (by omega) (hn₁.le.trans (by exact_mod_cast (by omega : n₁ ≤ n))) hu ht
  rw [pow_half n0]
  exact h n t u I J a1 hu ht (tw_min hp hp1 tn hI) (ind_min hp hp1 tn hJ)

theorem template_crossing (p : ℝ) (hp : 1/2 < p) (hp1 : p < 1) : ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, ∃ n₀ : ℕ,
    ∀ (n t : ℕ) (I J : ℝ), n₀ ≤ n → |(t:ℝ)/n - 4/5| ≤ δ → IsTw p n t I → IsInd p n t J →
      ((t:ℝ) < 4*n/5 - cp p*√n - K → J < I) ∧ (4*n/5 - cp p*√n + K < t → I < J) := by
  obtain ⟨L0, D0⟩ := logs hp hp1
  obtain ⟨δ, d0, K, n₀, h⟩ := one_crossing L0 D0
  refine ⟨min δ (1/5), lt_min d0 (by norm_num), K, n₀+1, fun n t I J hn hd hI hJ => ?_⟩
  obtain ⟨-, tn, -⟩ := near (by omega) (hd.trans (min_le_right _ _))
  exact h n t I J (by omega) (hd.trans (min_le_left _ _)) (tw_min hp hp1 tn hI) (ind_min hp hp1 tn hJ)

end FiniteMath.SymmBias
