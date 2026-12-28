module

public import Review.Tikhomirov.Threshold
public import Review.Tikhomirov.Inputs

@[expose] public section

/-!
# Lemma 5.1: the threshold of an incompressible vector

Tikhomirov, Lemma 5.1 (TeX 1536-1558): for `p ∈ (0, 1/2]`, `δ, ν ∈ (0, 1]` there
are `K > 0`, `L₀ ≥ 1` such that `T_p(x, L) ≤ K / √n` for `n ≥ 2`, `L ≥ L₀` and
`x ∈ Incomp_n(δ, ν)`. It is derived here from the Lévy–Kolmogorov–Rogozin
inequality for weighted Bernoulli sums (`Statements.lkrBernoulli`), which is a
hypothesis of the theorem.

The route differs from the paper's in one point. The paper takes the `⌊δ n⌋`
largest coordinates of `x` and shows that each is at least `ν / √n` in absolute
value; when `δ n < 1` that set is empty and the case is absorbed by the constant
`K = max(δ^{-1/2}, ν)`. Here the set `{i : |x_i| > ν / √n}` is used instead: for
an incompressible vector it has more than `δ n` elements (`incomp_spread`; the
inequality is between real numbers, so no integer part occurs and the set is
nonempty also when `δ n < 1`). The single-radius form of the inequality then
gives `L(∑ b_i x_i, t) ≤ C t / (ν √(p δ))` for every `t ≥ ν / √n`, and the
constants are

* `K = ν`,
* `L₀ = max(1, C / (ν √(p δ)))`, with `C` the universal constant of
  `lkrBernoulli`.

The hypotheses `δ ≤ 1`, `ν ≤ 1` and `n ≥ 2` of the lemma are not used (for
`ν = 1` the set `Incomp_n(δ, ν)` is empty, and membership of the sphere gives
`n ≥ 1`).
-/

namespace Tikhomirov.Rounding

open Finset

noncomputable section

/-- The sphere `S^{n-1}` is empty for `n = 0`. -/
theorem pos_of_mem_sphere {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ sphere n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp [sphere] at hx
  · exact h0

/-- Incompressible vectors are spread: more than `δ n` coordinates of
`x ∈ Incomp_n(δ, ν)` exceed `ν / √n` in absolute value. Otherwise the
restriction of `x` to those coordinates is a vector with at most `δ n` nonzero
coordinates at distance at most `ν` from `x`. -/
theorem incomp_spread {n : ℕ} {δ ν : ℝ} (hν : 0 < ν) {x : Fin n → ℝ}
    (hx : x ∈ Incomp n δ ν) :
    δ * n < ((univ.filter fun i => ν / Real.sqrt n < |x i|).card : ℝ) := by
  have hn : 0 < n := pos_of_mem_sphere hx.1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  by_contra hc
  rw [not_lt] at hc
  refine hx.2 ⟨hx.1, fun i => if ν / Real.sqrt n < |x i| then x i else 0, ?_, ?_⟩
  · unfold suppCard
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hc
    intro i hi
    rw [mem_filter] at hi ⊢
    refine ⟨mem_univ i, ?_⟩
    by_contra h
    exact hi.2 (ite_eq_right h)
  · unfold l2norm
    refine (Real.sqrt_le_sqrt ?_).trans (le_of_eq (Real.sqrt_sq hν.le))
    have hterm : ∀ i : Fin n,
        ((x - fun i => if ν / Real.sqrt n < |x i| then x i else 0) i) ^ 2 ≤ ν ^ 2 / n := by
      intro i
      show (x i - (if ν / Real.sqrt n < |x i| then x i else 0)) ^ 2 ≤ ν ^ 2 / n
      by_cases h : ν / Real.sqrt n < |x i|
      · rw [ite_eq_left h, sub_self, zero_pow two_ne_zero]
        exact div_nonneg (sq_nonneg ν) hnR.le
      · rw [ite_eq_right h, sub_zero, ← sq_abs (x i)]
        have h1 : |x i| ^ 2 ≤ (ν / Real.sqrt n) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp h) 2
        rwa [div_pow, Real.sq_sqrt hnR.le] at h1
    calc ∑ i, ((x - fun i => if ν / Real.sqrt n < |x i| then x i else 0) i) ^ 2
        ≤ ∑ _i : Fin n, ν ^ 2 / n := sum_le_sum fun i _ => hterm i
      _ = ν ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- The bound behind Lemma 5.1, for one radius: if `x ∈ Incomp_n(δ, ν)` and
`t ≥ ν / √n` then `L(∑ b_i x_i, t) · ν √(p δ) ≤ C t`, where `C` is any constant
for which the Bernoulli form of the Lévy–Kolmogorov–Rogozin inequality holds. -/
theorem bernLevy_incomp_le {C : ℝ}
    (hlkr : ∀ (p : ℝ) (m : ℕ) (a : Fin m → ℝ) (R : ℝ), 0 < p → p < 1 → 0 < R →
      bernLevy p a R * Real.sqrt (min p (1 - p) * ∑ i, min |a i| R ^ 2) ≤ C * R)
    {p δ ν : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hν : 0 < ν) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ Incomp n δ ν) {t : ℝ} (ht0 : 0 < t) (ht : ν / Real.sqrt n ≤ t) :
    bernLevy p x t * (ν * Real.sqrt (p * δ)) ≤ C * t := by
  have hn : 0 < n := pos_of_mem_sphere hx.1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hS := incomp_spread hν hx
  have hsum : δ * ν ^ 2 ≤ ∑ i, min |x i| t ^ 2 :=
    calc δ * ν ^ 2 = δ * n * (ν / Real.sqrt n) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hnR.le]
          field_simp
      _ ≤ ((univ.filter fun i => ν / Real.sqrt n < |x i|).card : ℝ) * (ν / Real.sqrt n) ^ 2 :=
          mul_le_mul_of_nonneg_right hS.le (sq_nonneg _)
      _ = ∑ _i ∈ univ.filter fun i => ν / Real.sqrt n < |x i|, (ν / Real.sqrt n) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ univ.filter fun i => ν / Real.sqrt n < |x i|, min |x i| t ^ 2 :=
          sum_le_sum fun i hi =>
            pow_le_pow_left₀ (div_nonneg hν.le hsq.le)
              (le_min (mem_filter.mp hi).2.le ht) 2
      _ ≤ ∑ i, min |x i| t ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
  have h1 := hlkr p n x t hp0 (by linarith) ht0
  rw [min_eq_left (by linarith : p ≤ 1 - p)] at h1
  have hroot : ν * Real.sqrt (p * δ) ≤ Real.sqrt (p * ∑ i, min |x i| t ^ 2) :=
    calc ν * Real.sqrt (p * δ) = Real.sqrt (ν ^ 2 * (p * δ)) := by
          rw [Real.sqrt_mul (sq_nonneg ν), Real.sqrt_sq hν.le]
      _ ≤ Real.sqrt (p * ∑ i, min |x i| t ^ 2) :=
          Real.sqrt_le_sqrt (by
            calc ν ^ 2 * (p * δ) = p * (δ * ν ^ 2) := by ring
              _ ≤ p * ∑ i, min |x i| t ^ 2 := mul_le_mul_of_nonneg_left hsum hp0.le)
  exact (mul_le_mul_of_nonneg_left hroot (bernLevy_nonneg hp0.le (by linarith) x t)).trans h1

/-- **Lemma 5.1** in explicit form: if the Bernoulli form of the
Lévy–Kolmogorov–Rogozin inequality holds with the constant `C`, then for
`p ∈ (0, 1/2]`, `δ > 0`, `ν > 0`, every `x ∈ Incomp_n(δ, ν)` and every
`L ≥ max(1, C / (ν √(p δ)))` one has `T_p(x, L) ≤ ν / √n`. -/
theorem threshold_le_of_incomp {C : ℝ}
    (hlkr : ∀ (p : ℝ) (m : ℕ) (a : Fin m → ℝ) (R : ℝ), 0 < p → p < 1 → 0 < R →
      bernLevy p a R * Real.sqrt (min p (1 - p) * ∑ i, min |a i| R ^ 2) ≤ C * R)
    {p δ ν : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hδ0 : 0 < δ) (hν0 : 0 < ν) {n : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ Incomp n δ ν) {L : ℝ}
    (hL : max 1 (C / (ν * Real.sqrt (p * δ))) ≤ L) :
    threshold p x L ≤ ν / Real.sqrt n := by
  have hn : 0 < n := pos_of_mem_sphere hx.1
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  refine Real.sSup_le (fun t ht => ?_) (div_nonneg hν0.le hsq.le)
  obtain ⟨ht0, _, hlt⟩ := ht
  by_contra hc
  rw [not_le] at hc
  have hpos : 0 < ν * Real.sqrt (p * δ) :=
    mul_pos hν0 (Real.sqrt_pos.mpr (mul_pos hp0 hδ0))
  have h2 := bernLevy_incomp_le hlkr hp0 hp1 hν0 hx ht0 hc.le
  have h3 : bernLevy p x t ≤ C / (ν * Real.sqrt (p * δ)) * t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    exact h2
  have h4 : C / (ν * Real.sqrt (p * δ)) * t ≤ L * t :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hL) ht0.le
  linarith

/-- **Lemma 5.1** (TeX 1536-1542) from the Lévy–Kolmogorov–Rogozin inequality
for weighted Bernoulli sums, with `K = ν` and `L₀ = max(1, C / (ν √(p δ)))`. -/
theorem thresholdBound_of_lkrBernoulli (h : Statements.lkrBernoulli) :
    Statements.thresholdBound := by
  obtain ⟨C, _, hlkr⟩ := h
  intro p δ ν hp0 hp1 hδ0 _ hν0 _
  exact ⟨ν, max 1 (C / (ν * Real.sqrt (p * δ))), hν0, le_max_left _ _,
    fun _ _ _ hL _ hx => threshold_le_of_incomp hlkr hp0 hp1 hδ0 hν0 hx hL⟩

/-- The same with the paper's constant `K = max(δ^{-1/2}, ν)` (TeX 1556), which
is at least `ν`. -/
theorem threshold_le_paperK {C : ℝ}
    (hlkr : ∀ (p : ℝ) (m : ℕ) (a : Fin m → ℝ) (R : ℝ), 0 < p → p < 1 → 0 < R →
      bernLevy p a R * Real.sqrt (min p (1 - p) * ∑ i, min |a i| R ^ 2) ≤ C * R)
    {p δ ν : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hδ0 : 0 < δ) (hν0 : 0 < ν) {n : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ Incomp n δ ν) {L : ℝ}
    (hL : max 1 (C / (ν * Real.sqrt (p * δ))) ≤ L) :
    threshold p x L ≤ max ((Real.sqrt δ)⁻¹) ν / Real.sqrt n :=
  (threshold_le_of_incomp hlkr hp0 hp1 hδ0 hν0 hx hL).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end

end Tikhomirov.Rounding
