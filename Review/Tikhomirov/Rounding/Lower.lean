module

public import Review.Tikhomirov.Rounding.Round

@[expose] public section

/-!
# Lemma 5.3, second part: the concentration function survives the rounding

Proof of the third property of Lemma 5.3 (TeX 1718-1771). Fix a centre `λ'`.
The *escape* of the rounding outcome `ω` is

`escape p y λ' ω = P_b{ |Y_b - λ'| ≤ √n and |Ỹ_b(ω) - λ'| > 2√n }`,

the Bernoulli weight of `({0,1}^n \ S_{λ'}(√n)) ∩ S̃_{λ'}(2√n)` (TeX 1741-1742).

* `expect_escape_le`: `E escape ≤ (1/4) P_b{|Y_b - λ'| ≤ √n}` (TeX 1731-1746);
* `prob_escape_gt_le`: by Markov, the escape exceeds `(3/4) Q` with probability
  at most `1/3` (TeX 1747-1755);
* `levy_rnd_ge`: if the escape is at most `(3/4) Q` then
  `L(∑ b_i ξ_i, √n) ≥ Q / 8`, where `Q = P_b{|Y_b - λ'| ≤ √n}` (TeX 1759-1771).
  The paper says "this immediately implies"; the argument is that the interval
  `[λ' - 2√n, λ' + 2√n]` is the union of the two intervals of radius `√n`
  centred at `λ' ± √n`, so one of them carries at least half of the mass.
-/

namespace Tikhomirov.Rounding

open Finset

noncomputable section

variable {n : ℕ}

/-- The escape of the rounding outcome `ω` for the centre `λ'`: the Bernoulli
weight of the `v` with `|∑ v_i y_i - λ'| ≤ √n` and `|∑ v_i ξ_i - λ'| > 2√n`. -/
def escape (p : ℝ) (y : Fin n → ℝ) (lam : ℝ) (ω : Fin n → Bool) : ℝ :=
  prob (bernVec p (Fin n)) fun v =>
    |bsum y v - lam| ≤ Real.sqrt n ∧
      2 * Real.sqrt n < |bsum (fun i => (rnd y ω i : ℝ)) v - lam|

theorem escape_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ) (lam : ℝ)
    (ω : Fin n → Bool) : 0 ≤ escape p y lam ω :=
  (isLaw_bernVec hp0 hp1 (Fin n)).prob_nonneg _

/-- The expected escape is at most a quarter of the mass of the interval
(TeX 1731-1746). -/
theorem expect_escape_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n) (y : Fin n → ℝ)
    (lam : ℝ) :
    expect (rndW y) (escape p y lam)
      ≤ 1 / 4 * prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ Real.sqrt n) := by
  have hβ := (isLaw_bernVec hp0 hp1 (Fin n)).nonneg
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hpt : ∀ v : Fin n → Bool,
      prob (rndW y) (fun ω => |bsum y v - lam| ≤ Real.sqrt n ∧
          2 * Real.sqrt n < |bsum (fun i => (rnd y ω i : ℝ)) v - lam|)
        ≤ 1 / 4 * ind (|bsum y v - lam| ≤ Real.sqrt n) := by
    intro v
    by_cases hv : |bsum y v - lam| ≤ Real.sqrt n
    · rw [ind_of hv, mul_one]
      refine (prob_mono (isLaw_rndW y).nonneg fun ω hω => ?_).trans
        ((prob_rnd_far_le y v hsq).trans (le_of_eq ?_))
      · have h := abs_sub_le (bsum (fun i => (rnd y ω i : ℝ)) v) (bsum y v) lam
        have h' := abs_sub_comm (bsum (fun i => (rnd y ω i : ℝ)) v) (bsum y v)
        linarith [hω.2]
      · rw [Real.sq_sqrt hnR.le, div_eq_div_iff (mul_ne_zero four_ne_zero hnR.ne') four_ne_zero]
        ring
    · rw [ind_of_not hv, mul_zero, prob_eq_zero _ fun ω h => hv h.1]
  have e : expect (rndW y) (escape p y lam)
      = ∑ v, bernVec p (Fin n) v * prob (rndW y) (fun ω =>
          |bsum y v - lam| ≤ Real.sqrt n ∧
            2 * Real.sqrt n < |bsum (fun i => (rnd y ω i : ℝ)) v - lam|) :=
    expect_prob_comm (rndW y) (bernVec p (Fin n)) fun ω v =>
      |bsum y v - lam| ≤ Real.sqrt n ∧
        2 * Real.sqrt n < |bsum (fun i => (rnd y ω i : ℝ)) v - lam|
  rw [e]
  calc ∑ v, bernVec p (Fin n) v * prob (rndW y) (fun ω =>
          |bsum y v - lam| ≤ Real.sqrt n ∧
            2 * Real.sqrt n < |bsum (fun i => (rnd y ω i : ℝ)) v - lam|)
      ≤ ∑ v, bernVec p (Fin n) v * (1 / 4 * ind (|bsum y v - lam| ≤ Real.sqrt n)) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpt v) (hβ v)
    _ = 1 / 4 * prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ Real.sqrt n) := by
        unfold prob
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by ring

/-- Markov for the escape (TeX 1747-1755): if `E escape ≤ Q / 4` with `Q > 0`
then the escape exceeds `(3/4) Q` with probability at most `1/3`. -/
theorem prob_escape_gt_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ) (lam : ℝ)
    {Q : ℝ} (hQ : 0 < Q) (hE : expect (rndW y) (escape p y lam) ≤ 1 / 4 * Q) :
    prob (rndW y) (fun ω => 3 / 4 * Q < escape p y lam ω) ≤ 1 / 3 := by
  have ha : 0 < 3 / 4 * Q := mul_pos (by norm_num) hQ
  refine (prob_mono (isLaw_rndW y).nonneg fun ω h => h.le).trans ?_
  refine (prob_ge_le_expect_div (isLaw_rndW y).nonneg
    (fun ω => escape_nonneg hp0 hp1 y lam ω) ha).trans ?_
  rw [div_le_iff₀ ha]
  linarith

/-- If the escape is at most three quarters of the mass `Q` of the interval of
radius `√n` about `λ'`, then the concentration function of the rounded sum at
radius `√n` is at least `Q / 8` (TeX 1759-1771). -/
theorem levy_rnd_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ) (lam : ℝ)
    (ω : Fin n → Bool)
    (hω : escape p y lam ω
      ≤ 3 / 4 * prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ Real.sqrt n)) :
    1 / 8 * prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ Real.sqrt n)
      ≤ bernLevy p (fun i => (rnd y ω i : ℝ)) (Real.sqrt n) := by
  have hβ := (isLaw_bernVec hp0 hp1 (Fin n)).nonneg
  have hω' : prob (bernVec p (Fin n)) (fun v =>
        |bsum y v - lam| ≤ Real.sqrt n ∧
          2 * Real.sqrt n < |bsum (fun i => (rnd y ω i : ℝ)) v - lam|)
      ≤ 3 / 4 * prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ Real.sqrt n) := hω
  have hA := prob_or_le hβ
    (fun v => |bsum y v - lam| ≤ Real.sqrt n ∧
      2 * Real.sqrt n < |bsum (fun i => (rnd y ω i : ℝ)) v - lam|)
    (fun v => |bsum (fun i => (rnd y ω i : ℝ)) v - (lam - Real.sqrt n)| ≤ Real.sqrt n ∨
      |bsum (fun i => (rnd y ω i : ℝ)) v - (lam + Real.sqrt n)| ≤ Real.sqrt n)
  have hB := prob_or_le hβ
    (fun v => |bsum (fun i => (rnd y ω i : ℝ)) v - (lam - Real.sqrt n)| ≤ Real.sqrt n)
    (fun v => |bsum (fun i => (rnd y ω i : ℝ)) v - (lam + Real.sqrt n)| ≤ Real.sqrt n)
  have hm : prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ Real.sqrt n)
      ≤ prob (bernVec p (Fin n)) (fun v =>
        (|bsum y v - lam| ≤ Real.sqrt n ∧
          2 * Real.sqrt n < |bsum (fun i => (rnd y ω i : ℝ)) v - lam|) ∨
        (|bsum (fun i => (rnd y ω i : ℝ)) v - (lam - Real.sqrt n)| ≤ Real.sqrt n ∨
          |bsum (fun i => (rnd y ω i : ℝ)) v - (lam + Real.sqrt n)| ≤ Real.sqrt n)) := by
    refine prob_mono hβ fun v hv => ?_
    by_cases hb : 2 * Real.sqrt n < |bsum (fun i => (rnd y ω i : ℝ)) v - lam|
    · exact Or.inl ⟨hv, hb⟩
    · have h2 := abs_le.mp (not_lt.mp hb)
      refine Or.inr ?_
      by_cases hc : bsum (fun i => (rnd y ω i : ℝ)) v ≤ lam
      · exact Or.inl (abs_le.mpr ⟨by linarith [h2.1], by linarith⟩)
      · exact Or.inr (abs_le.mpr ⟨by linarith [not_le.mp hc], by linarith [h2.2]⟩)
  have hL1 := prob_le_levy (bernVec p (Fin n)) (bsum fun i => (rnd y ω i : ℝ))
    (Real.sqrt n) (lam - Real.sqrt n)
  have hL2 := prob_le_levy (bernVec p (Fin n)) (bsum fun i => (rnd y ω i : ℝ))
    (Real.sqrt n) (lam + Real.sqrt n)
  have hlev : bernLevy p (fun i => (rnd y ω i : ℝ)) (Real.sqrt n)
      = levy (bernVec p (Fin n)) (bsum fun i => (rnd y ω i : ℝ)) (Real.sqrt n) := rfl
  rw [hlev]
  linarith

end

end Tikhomirov.Rounding
