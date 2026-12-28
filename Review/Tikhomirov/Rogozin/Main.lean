module

public import Review.Tikhomirov.Inputs
public import Review.Tikhomirov.Levy
public import Review.Tikhomirov.Rogozin.General

@[expose] public section

/-!
# The Lévy–Kolmogorov–Rogozin inequality in the project's model

`lkrBernoulli_holds` proves `Tikhomirov.Statements.lkrBernoulli` (the form of
Lemma 3.1 of the paper that the paper uses), with the constant `C = 12`:

`L(∑ b_i a_i, R) · √(min(p, 1-p) · ∑ min(|a_i|, R)²) ≤ 12 R`.

`bernLevy_le_of_abs_ge` is the special case in which `|x_i| ≥ r` on a set `I`,
with the better constant `3`:
`L(∑ b_i x_i, t) ≤ 3 (t / r) / √(#I · min(p, 1-p))` for `t ≥ r`;
`bernLevy_scaled_le` is its scaled form and `prob_bernVec_integer_window` the
form for integer coefficients and windows of integers.

The proofs are in `Rogozin/General.lean` and `Rogozin/Bernoulli.lean`, in the
notation of those files (`wt`, `Rogozin.bsum`); `prob_bernVec_abs` translates.
-/

namespace Tikhomirov.Rogozin

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The two definitions of the sum `∑ b_i x_i` agree. -/
theorem bsum_eq (x : ι → ℝ) (v : ι → Bool) :
    _root_.Tikhomirov.bsum x v = Rogozin.bsum x v :=
  (bsum_eq_sum_mul x v).symm

/-- The probability of the project's model, in the notation of this directory. -/
theorem prob_bernVec_abs (p : ℝ) (x : ι → ℝ) (t lam : ℝ) :
    prob (bernVec p ι) (fun v => |_root_.Tikhomirov.bsum x v - lam| ≤ t)
      = ∑ v, wt p v * (if |Rogozin.bsum x v - lam| ≤ t then 1 else 0) := by
  refine Finset.sum_congr rfl fun v _ => ?_
  show wt p v * ind (|_root_.Tikhomirov.bsum x v - lam| ≤ t) = _
  rw [bsum_eq x v]
  by_cases h : |Rogozin.bsum x v - lam| ≤ t
  · rw [ind_of h, ite_eq_left h]
  · rw [ind_of_not h, ite_eq_right h]

/-- **Coefficients bounded below on a set.** If `|x_i| ≥ r > 0` for `i` in a
nonempty set `I` and `t ≥ r`, then
`L(∑ b_i x_i, t) ≤ 3 (t / r) / √(#I · min(p, 1-p))`. -/
theorem bernLevy_le_of_abs_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ι → ℝ) {r : ℝ}
    (hr : 0 < r) (I : Finset ι) (hI : I.Nonempty) (hx : ∀ i ∈ I, r ≤ |x i|) {t : ℝ}
    (ht : r ≤ t) :
    bernLevy p x t ≤ 3 * (t / r) / Real.sqrt ((#I : ℝ) * min p (1 - p)) :=
  levy_le fun lam => by
    rw [prob_bernVec_abs p x t lam]
    exact bernoulli_abs_le hp0 hp1 x hr I hI hx ht lam

/-- The scaled form: if `|x_i| ≥ ρ > 0` on a nonempty set `I` and `τ ≥ 1`, then
`L(∑ b_i x_i, ρ τ) ≤ 3 τ / √(#I · min(p, 1-p))`. -/
theorem bernLevy_scaled_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ι → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (I : Finset ι) (hI : I.Nonempty) (hx : ∀ i ∈ I, ρ ≤ |x i|) {τ : ℝ}
    (hτ : 1 ≤ τ) :
    bernLevy p x (ρ * τ) ≤ 3 * τ / Real.sqrt ((#I : ℝ) * min p (1 - p)) := by
  have h := bernLevy_le_of_abs_ge hp0 hp1 x hρ I hI hx (t := ρ * τ)
    (le_mul_of_one_le_right hρ.le hτ)
  rwa [mul_div_cancel_left₀ τ hρ.ne'] at h

/-- The probability of the project's model is `bprob`. -/
theorem prob_bernVec_eq_bprob (p : ℝ) (E : (ι → Bool) → Prop) :
    prob (bernVec p ι) E = bprob p E := by
  unfold bprob
  refine Finset.sum_congr rfl fun v _ => ?_
  show wt p v * ind (E v) = _
  by_cases h : E v
  · rw [ind_of h, ite_eq_left h]
  · rw [ind_of_not h, ite_eq_right h]

/-- **Integer windows** (the use in Lemma 4.4 of the paper, TeX 719-726). If
`|X_i| > N` on a nonempty set `I` and any two elements of `J` differ by less
than `N` (for instance `J` an interval of at most `N` integers), then
`P(∑ b_i X_i ∈ t₀ - J) ≤ 2 / √(#I · min(p, 1-p))`. -/
theorem prob_bernVec_integer_window {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (X : ι → ℤ) {N : ℕ}
    (I : Finset ι) (hI : I.Nonempty) (hX : ∀ i ∈ I, (N : ℤ) < |X i|) (J : Set ℤ)
    (hJ : ∀ y ∈ J, ∀ z ∈ J, |y - z| < (N : ℤ)) (t0 : ℤ) :
    prob (bernVec p ι) (fun v => t0 - (∑ i, if v i then X i else 0) ∈ J)
      ≤ 2 / Real.sqrt ((#I : ℝ) * min p (1 - p)) := by
  rw [prob_bernVec_eq_bprob]
  exact bernoulli_integer_window hp0 hp1 X I hI hX J hJ t0

/-- The inequality of `Statements.lkrBernoulli` for an arbitrary finite index
type, with the constant `12`. -/
theorem bernLevy_mul_sqrt_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : ι → ℝ) {R : ℝ}
    (hR : 0 < R) :
    bernLevy p a R * Real.sqrt (min p (1 - p) * ∑ i, min |a i| R ^ 2) ≤ 12 * R := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (min p (1 - p) * ∑ i, min |a i| R ^ 2) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg _
  rcases hs0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    positivity
  · have hle : bernLevy p a R ≤ 12 * R / s := levy_le fun lam => by
      rw [prob_bernVec_abs p a R lam, le_div_iff₀ hpos, hs]
      exact bernoulli_kolmogorov_rogozin hp0 hp1 a hR lam
    calc bernLevy p a R * s ≤ 12 * R / s * s := mul_le_mul_of_nonneg_right hle hs0
      _ = 12 * R := div_mul_cancel₀ _ hpos.ne'

/-- **Lévy–Kolmogorov–Rogozin for weighted Bernoulli sums**
(`Statements.lkrBernoulli`), with `C = 12`. -/
theorem lkrBernoulli_holds : Tikhomirov.Statements.lkrBernoulli :=
  ⟨12, by norm_num, fun _ _ a _ hp0 hp1 hR => bernLevy_mul_sqrt_le hp0 hp1 a hR⟩

end Tikhomirov.Rogozin
