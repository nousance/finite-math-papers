module

public import Review.Tikhomirov.Levy
public import Review.Tikhomirov.Inputs
public import Review.Tikhomirov.Statements
public import Review.Tikhomirov.SingleVector

@[expose] public section

/-!
# The claim of TeX 403-407 from the Bernoulli Rogozin inequality

The paper asserts (TeX 403-407) that for `p ∈ (0, 1/2]` there is `r = r(p) > 0`
with `L(∑ b_i x_i, r) ≤ 1 - p` for every unit vector `x`, and refers to the
central limit theorem for the case of a small `ℓ_∞`-norm (TeX 408-412). Here
the claim (`Statements.bernoulliLevyBound`) is derived from the
Lévy–Kolmogorov–Rogozin inequality for weighted Bernoulli sums
(`Statements.lkrBernoulli`), without any limit theorem.

With `C` the constant of `lkrBernoulli`, take `r = (1 - p) √p / (2 C)`.

* If `|x_i| > 2 r` for some `i`: `L(∑ b_j x_j, r) ≤ L(b_i x_i, r)`
  (`bernLevy_le_levy_sum_subset`), and an interval of length `2 r` cannot
  contain both `0` and `x_i`, so `L(b_i x_i, r) ≤ max(p, 1 - p) = 1 - p`
  (`prob_bern_mul_le`, `levy_single_le`).
* Otherwise `min(|x_i|, 2 r) = |x_i|` for all `i`, `∑ min(|x_i|, 2 r)² = 1`,
  and `lkrBernoulli` at radius `2 r` gives
  `L(∑ b_i x_i, 2 r) √p ≤ 2 C r = (1 - p) √p`.

Lemma 3.5 follows by `auxSingleVector_of_bernoulliLevyBound`.
-/

namespace Tikhomirov.Compressible

open Finset

noncomputable section

/-- One Bernoulli variable: `P{|b a - λ| ≤ r} ≤ 1 - p` when `2 r < |a|` and
`p ≤ 1/2`. -/
theorem prob_bern_mul_le {p a r : ℝ} (hp1 : p ≤ 1 / 2) (ha : 2 * r < |a|)
    (lam : ℝ) : prob (bern p) (fun b => |bit b * a - lam| ≤ r) ≤ 1 - p := by
  have h : prob (bern p) (fun b => |bit b * a - lam| ≤ r)
      = p * ind (|1 * a - lam| ≤ r) + (1 - p) * ind (|0 * a - lam| ≤ r) := by
    unfold prob
    rw [Fintype.sum_bool]
    rfl
  rw [h, one_mul, zero_mul, zero_sub, abs_neg]
  by_cases h1 : |a - lam| ≤ r
  · have h2 : ¬|lam| ≤ r := by
      intro h2
      have h3 := abs_sub_abs_le_abs_sub a lam
      linarith
    rw [ind_of h1, ind_of_not h2]
    linarith
  · rw [ind_of_not h1]
    have h2 := mul_le_mul_of_nonneg_left (ind_le_one (|lam| ≤ r)) (by linarith : (0 : ℝ) ≤ 1 - p)
    linarith

/-- `L(b_i x_i, r) ≤ 1 - p` when `2 r < |x_i|` and `p ≤ 1/2`. -/
theorem levy_single_le {n : ℕ} {p r : ℝ} (hp1 : p ≤ 1 / 2) (x : Fin n → ℝ)
    (i : Fin n) (hi : 2 * r < |x i|) :
    levy (bernVec p (Fin n)) (fun v => ∑ j ∈ ({i} : Finset (Fin n)), bit (v j) * x j) r
      ≤ 1 - p := by
  refine levy_le fun lam => ?_
  have h : prob (piW fun _ : Fin n => bern p) (fun v => |bit (v i) * x i - lam| ≤ r)
      = prob (bern p) (fun b => |bit b * x i - lam| ≤ r) :=
    prob_piW_coord (μ := fun _ : Fin n => bern p) (fun _ => sum_bern p) i
      (fun b => |bit b * x i - lam| ≤ r)
  have h' : prob (bernVec p (Fin n))
        (fun v => |∑ j ∈ ({i} : Finset (Fin n)), bit (v j) * x j - lam| ≤ r)
      = prob (piW fun _ : Fin n => bern p) (fun v => |bit (v i) * x i - lam| ≤ r) :=
    prob_congr _ fun v => by rw [sum_singleton]
  rw [h', h]
  exact prob_bern_mul_le hp1 hi lam

/-- The claim of TeX 403-407 follows from the Lévy–Kolmogorov–Rogozin
inequality for weighted Bernoulli sums; no limit theorem is used. -/
theorem bernoulliLevyBound_of_lkrBernoulli (h : Statements.lkrBernoulli) :
    Statements.bernoulliLevyBound := by
  obtain ⟨C, hC, hlkr⟩ := h
  intro p hp0 hp1
  have hq : 0 < 1 - p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 - p) * Real.sqrt p / (2 * C) := ⟨_, rfl⟩
  have hC2' : 2 * C ≠ 0 := by positivity
  have hr0 : 0 < r := by
    rw [hr]
    exact div_pos (mul_pos hq hsp) (by linarith)
  refine ⟨r, hr0, ?_⟩
  intro n x hx
  have hx' : ∑ i, x i ^ 2 = 1 := hx
  by_cases hbig : ∃ i, 2 * r < |x i|
  · obtain ⟨i, hi⟩ := hbig
    exact (bernLevy_le_levy_sum_subset hp0.le (by linarith) x r {i}).trans
      (levy_single_le hp1 x i hi)
  · have hsmall : ∀ i, |x i| ≤ 2 * r := fun i => not_lt.mp fun hi => hbig ⟨i, hi⟩
    have hmin : ∑ i, min |x i| (2 * r) ^ 2 = 1 := by
      calc ∑ i, min |x i| (2 * r) ^ 2 = ∑ i, x i ^ 2 :=
            sum_congr rfl fun i _ => by rw [min_eq_left (hsmall i), sq_abs]
        _ = 1 := hx'
    have hl := hlkr p n x (2 * r) hp0 (by linarith) (by linarith)
    rw [hmin, mul_one, min_eq_left (by linarith : p ≤ 1 - p)] at hl
    have hmono : bernLevy p x r ≤ bernLevy p x (2 * r) :=
      bernLevy_mono hp0.le (by linarith : p ≤ 1) x (by linarith : r ≤ 2 * r)
    have hC2 : C * (2 * r) = (1 - p) * Real.sqrt p := by
      calc C * (2 * r) = r * (2 * C) := by ring
        _ = (1 - p) * Real.sqrt p := by rw [hr, div_mul_cancel₀ _ hC2']
    rw [hC2] at hl
    have h3 := le_of_mul_le_mul_right hl hsp
    linarith

/-- **Lemma 3.5** (TeX 392-400) from the Lévy–Kolmogorov–Rogozin inequality
for weighted Bernoulli sums. -/
theorem auxSingleVector_holds_of_lkrBernoulli (h : Statements.lkrBernoulli) :
    Statements.auxSingleVector :=
  auxSingleVector_of_bernoulliLevyBound (bernoulliLevyBound_of_lkrBernoulli h)

end

end Tikhomirov.Compressible
