module

public import Review.RareZero.Rounding.Basic

@[expose] public section

/-! # Concentration lower bound after bounded-coefficient rounding

The escape estimate and the two-interval covering prove that rounding retains
at least one eighth of the original concentration at radius `sqrt n`.
-/

namespace RareZero.Rounding
open Finset Tikhomirov Tikhomirov.Rounding
noncomputable section

variable {n : ℕ} {Ω : Type*} [Fintype Ω]
variable {μ : Ω → ℝ} {coeff : Ω → Fin n → ℝ}

/-- The escape of the rounding outcome `ω` for the centre `λ'`: the finite coefficient
weight of the `v` with `|∑ v_i y_i - λ'| ≤ √n` and `|∑ v_i ξ_i - λ'| > 2√n`. -/
def escape (μ : Ω → ℝ) (coeff : Ω → Fin n → ℝ) (y : Fin n → ℝ) (lam : ℝ) (ω : Fin n → Bool) : ℝ :=
  prob μ fun v =>
    |linearSum (coeff v) y - lam| ≤ Real.sqrt n ∧
      2 * Real.sqrt n < |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - lam|

theorem escape_nonneg (hμ : IsLaw μ) (y : Fin n → ℝ) (lam : ℝ)
    (ω : Fin n → Bool) : 0 ≤ escape μ coeff y lam ω :=
  hμ.prob_nonneg _

/-- The expected escape is at most a quarter of the mass of the interval
(TeX 1731-1746). -/
theorem expect_escape_le (hμ : IsLaw μ)
    (hcoeff : ∀ v i, |coeff v i| ≤ 1) (hn : 0 < n) (y : Fin n → ℝ)
    (lam : ℝ) :
    expect (rndW y) (escape μ coeff y lam)
      ≤ 1 / 4 * prob μ (fun v => |linearSum (coeff v) y - lam| ≤ Real.sqrt n) := by
  have hβ := hμ.nonneg
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hpt : ∀ v : Ω,
      prob (rndW y) (fun ω => |linearSum (coeff v) y - lam| ≤ Real.sqrt n ∧
          2 * Real.sqrt n < |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - lam|)
        ≤ 1 / 4 * ind (|linearSum (coeff v) y - lam| ≤ Real.sqrt n) := by
    intro v
    by_cases hv : |linearSum (coeff v) y - lam| ≤ Real.sqrt n
    · rw [ind_of hv, mul_one]
      refine (prob_mono (isLaw_rndW y).nonneg fun ω hω => ?_).trans
        ((prob_rnd_far_le y (coeff v) (hcoeff v) hsq).trans (le_of_eq ?_))
      · have h := abs_sub_le (linearSum (coeff v) (fun i => (rnd y ω i : ℝ))) (linearSum (coeff v) y) lam
        have h' := abs_sub_comm (linearSum (coeff v) (fun i => (rnd y ω i : ℝ))) (linearSum (coeff v) y)
        linarith [hω.2]
      · rw [Real.sq_sqrt hnR.le, div_eq_div_iff (mul_ne_zero four_ne_zero hnR.ne') four_ne_zero]
        ring
    · rw [ind_of_not hv, mul_zero, prob_eq_zero _ fun ω h => hv h.1]
  have e : expect (rndW y) (escape μ coeff y lam)
      = ∑ v, μ v * prob (rndW y) (fun ω =>
          |linearSum (coeff v) y - lam| ≤ Real.sqrt n ∧
            2 * Real.sqrt n < |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - lam|) :=
    expect_prob_comm (rndW y) μ fun ω v =>
      |linearSum (coeff v) y - lam| ≤ Real.sqrt n ∧
        2 * Real.sqrt n < |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - lam|
  rw [e]
  calc ∑ v, μ v * prob (rndW y) (fun ω =>
          |linearSum (coeff v) y - lam| ≤ Real.sqrt n ∧
            2 * Real.sqrt n < |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - lam|)
      ≤ ∑ v, μ v * (1 / 4 * ind (|linearSum (coeff v) y - lam| ≤ Real.sqrt n)) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpt v) (hβ v)
    _ = 1 / 4 * prob μ (fun v => |linearSum (coeff v) y - lam| ≤ Real.sqrt n) := by
        unfold prob
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by ring

/-- Markov for the escape (TeX 1747-1755): if `E escape ≤ Q / 4` with `Q > 0`
then the escape exceeds `(3/4) Q` with probability at most `1/3`. -/
theorem prob_escape_gt_le (hμ : IsLaw μ) (y : Fin n → ℝ) (lam : ℝ)
    {Q : ℝ} (hQ : 0 < Q) (hE : expect (rndW y) (escape μ coeff y lam) ≤ 1 / 4 * Q) :
    prob (rndW y) (fun ω => 3 / 4 * Q < escape μ coeff y lam ω) ≤ 1 / 3 := by
  have ha : 0 < 3 / 4 * Q := mul_pos (by norm_num) hQ
  refine (prob_mono (isLaw_rndW y).nonneg fun ω h => h.le).trans ?_
  refine (prob_ge_le_expect_div (isLaw_rndW y).nonneg
    (fun ω => escape_nonneg hμ y lam ω) ha).trans ?_
  rw [div_le_iff₀ ha]
  linarith

/-- If the escape is at most three quarters of the mass `Q` of the interval of
radius `√n` about `λ'`, then the concentration function of the rounded sum at
radius `√n` is at least `Q / 8` (TeX 1759-1771). -/
theorem levy_rnd_ge (hμ : IsLaw μ) (y : Fin n → ℝ) (lam : ℝ)
    (ω : Fin n → Bool)
    (hω : escape μ coeff y lam ω
      ≤ 3 / 4 * prob μ (fun v => |linearSum (coeff v) y - lam| ≤ Real.sqrt n)) :
    1 / 8 * prob μ (fun v => |linearSum (coeff v) y - lam| ≤ Real.sqrt n)
      ≤ coefficientLevy μ coeff (fun i => (rnd y ω i : ℝ)) (Real.sqrt n) := by
  have hβ := hμ.nonneg
  have hω' : prob μ (fun v =>
        |linearSum (coeff v) y - lam| ≤ Real.sqrt n ∧
          2 * Real.sqrt n < |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - lam|)
      ≤ 3 / 4 * prob μ (fun v => |linearSum (coeff v) y - lam| ≤ Real.sqrt n) := hω
  have hA := prob_or_le hβ
    (fun v => |linearSum (coeff v) y - lam| ≤ Real.sqrt n ∧
      2 * Real.sqrt n < |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - lam|)
    (fun v => |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - (lam - Real.sqrt n)| ≤ Real.sqrt n ∨
      |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - (lam + Real.sqrt n)| ≤ Real.sqrt n)
  have hB := prob_or_le hβ
    (fun v => |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - (lam - Real.sqrt n)| ≤ Real.sqrt n)
    (fun v => |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - (lam + Real.sqrt n)| ≤ Real.sqrt n)
  have hm : prob μ (fun v => |linearSum (coeff v) y - lam| ≤ Real.sqrt n)
      ≤ prob μ (fun v =>
        (|linearSum (coeff v) y - lam| ≤ Real.sqrt n ∧
          2 * Real.sqrt n < |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - lam|) ∨
        (|linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - (lam - Real.sqrt n)| ≤ Real.sqrt n ∨
          |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - (lam + Real.sqrt n)| ≤ Real.sqrt n)) := by
    refine prob_mono hβ fun v hv => ?_
    by_cases hb : 2 * Real.sqrt n < |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - lam|
    · exact Or.inl ⟨hv, hb⟩
    · have h2 := abs_le.mp (not_lt.mp hb)
      refine Or.inr ?_
      by_cases hc : linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) ≤ lam
      · exact Or.inl (abs_le.mpr ⟨by linarith [h2.1], by linarith⟩)
      · exact Or.inr (abs_le.mpr ⟨by linarith [not_le.mp hc], by linarith [h2.2]⟩)
  have hL1 := prob_le_levy μ (fun v => linearSum (coeff v) (fun i => (rnd y ω i : ℝ)))
    (Real.sqrt n) (lam - Real.sqrt n)
  have hL2 := prob_le_levy μ (fun v => linearSum (coeff v) (fun i => (rnd y ω i : ℝ)))
    (Real.sqrt n) (lam + Real.sqrt n)
  have hlev : coefficientLevy μ coeff (fun i => (rnd y ω i : ℝ)) (Real.sqrt n)
      = levy μ (fun v => linearSum (coeff v) (fun i => (rnd y ω i : ℝ))) (Real.sqrt n) := rfl
  rw [hlev]
  linarith

end

end RareZero.Rounding
