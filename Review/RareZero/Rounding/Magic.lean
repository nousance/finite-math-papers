module

public import Review.RareZero.Rounding.SmallBall
public import Review.RareZero.Rounding.Lower

@[expose] public section

/-!
# Explicit rounding for finite laws of bounded real coefficient vectors

This proves the full rounding result, including the coordinate-sum bound,
with constants `20` and `1/8`. Coefficient coordinates may be dependent.
-/

namespace RareZero.Rounding
open Finset Tikhomirov Tikhomirov.Rounding
noncomputable section

variable {n : ℕ} {Ω : Type*} [Fintype Ω]
variable {μ : Ω → ℝ} {coeff : Ω → Fin n → ℝ}

/-- Chebyshev for the total rounding error (TeX 1773-1776): the event
`(∑ y_i - ∑ ξ_i)² ≥ 12 n / 11` has probability at most `11/48`. -/
theorem prob_sum_far_le (hn : 0 < n) (y : Fin n → ℝ) :
    prob (rndW y) (fun ω => 12 * (n : ℝ) / 11 ≤ (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2)
      ≤ 11 / 48 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha : (0 : ℝ) < 12 * n / 11 := by positivity
  have h := Tikhomirov.Rounding.sum_rndW_sq_le y fun _ => true
  simp only [bsum_true] at h
  have h2 : (∑ ω, rndW y ω * (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2) / (12 * n / 11)
      ≤ 11 / 48 := by
    rw [div_le_iff₀ ha]
    linarith
  exact (prob_sq_ge_le (isLaw_rndW y).nonneg
    (fun ω => ∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ha).trans h2

/-- The pigeonhole of TeX 1778-1779: for `n ≥ 1` some outcome of the rounding
avoids the three bad events, and therefore has the last three properties of
Lemma 5.3, with constants `20`, `1/8` and `12/11`. -/
theorem exists_good_rounding (hμ : IsLaw μ) (hcoeff : ∀ v i, |coeff v i| ≤ 1) (hn : 0 < n)
    (y : Fin n → ℝ) {L : ℝ} (hL : 0 < L) (lam : ℝ)
    (hyp : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob μ (fun v => |linearSum (coeff v) y - lam| ≤ t) ≤ L * t) :
    ∃ ω : Fin n → Bool,
      (∀ t : ℝ, Real.sqrt n ≤ t →
        prob μ (fun v => |linearSum (coeff v) (fun i => (rnd y ω i : ℝ)) - lam| ≤ t)
          ≤ 20 * L * t) ∧
      1 / 8 * coefficientLevy μ coeff y (Real.sqrt n)
        ≤ coefficientLevy μ coeff (fun i => (rnd y ω i : ℝ)) (Real.sqrt n) ∧
      (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2 < 12 * n / 11 := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨K, hK⟩ := exists_scale_bound hL hn
  obtain ⟨lam', hlam'⟩ := exists_levy_eq μ (fun v => linearSum (coeff v) y) (Real.sqrt n)
  have hQdef : coefficientLevy μ coeff y (Real.sqrt n)
      = prob μ (fun v => |linearSum (coeff v) y - lam'| ≤ Real.sqrt n) := hlam'
  have hQpos : 0 < prob μ (fun v => |linearSum (coeff v) y - lam'| ≤ Real.sqrt n) := by
    rw [← hQdef]
    exact coefficientLevy_pos hμ coeff y hsq.le
  have hB1 := prob_bad_scales_le hμ hcoeff hn y hL lam hyp K
  have hB2 := prob_escape_gt_le hμ y lam' hQpos (expect_escape_le hμ hcoeff hn y lam')
  have hB3 := prob_sum_far_le hn y
  have hρ := isLaw_rndW y
  have hu1 := prob_or_le hρ.nonneg
    (fun ω => ∃ k ∈ range K,
      8 * L * (2 ^ k * Real.sqrt n) ≤ defect μ coeff y lam (2 ^ k * Real.sqrt n) ω)
    (fun ω =>
      3 / 4 * prob μ (fun v => |linearSum (coeff v) y - lam'| ≤ Real.sqrt n)
          < escape μ coeff y lam' ω ∨
        12 * (n : ℝ) / 11 ≤ (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2)
  have hu2 := prob_or_le hρ.nonneg
    (fun ω =>
      3 / 4 * prob μ (fun v => |linearSum (coeff v) y - lam'| ≤ Real.sqrt n)
        < escape μ coeff y lam' ω)
    (fun ω => 12 * (n : ℝ) / 11 ≤ (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2)
  obtain ⟨ω, hω⟩ := exists_not_of_prob_lt_one hρ
    (E := fun ω =>
      (∃ k ∈ range K,
        8 * L * (2 ^ k * Real.sqrt n) ≤ defect μ coeff y lam (2 ^ k * Real.sqrt n) ω) ∨
      (3 / 4 * prob μ (fun v => |linearSum (coeff v) y - lam'| ≤ Real.sqrt n)
          < escape μ coeff y lam' ω ∨
        12 * (n : ℝ) / 11 ≤ (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2))
    (by linarith)
  have hω1 : ¬∃ k ∈ range K,
      8 * L * (2 ^ k * Real.sqrt n) ≤ defect μ coeff y lam (2 ^ k * Real.sqrt n) ω :=
    fun h => hω (Or.inl h)
  have hω2 : ¬(3 / 4 * prob μ (fun v => |linearSum (coeff v) y - lam'| ≤ Real.sqrt n)
      < escape μ coeff y lam' ω) := fun h => hω (Or.inr (Or.inl h))
  have hω3 : ¬(12 * (n : ℝ) / 11 ≤ (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2) :=
    fun h => hω (Or.inr (Or.inr h))
  refine ⟨ω, ?_, ?_, not_le.mp hω3⟩
  · exact smallBall_of_good hμ hn y hL.le lam hyp ω
      (good_of_not_bad hμ y lam hK ω hω1)
  · rw [hQdef]
    exact levy_rnd_ge hμ y lam' ω (not_lt.mp hω2)

/-- The bounded-coefficient extension of Lemma 5.3, with the paper's
coordinate-sum bound: there is `y' ∈ ℤⁿ` with `‖y - y'‖_∞ ≤ 1`,
`P{|∑ c(v,i) y'_i - λ| ≤ t} ≤ 20 L t` for all `t ≥ √n`,
concentration at least one eighth of that of the original linear form, and
`|∑ y_i - ∑ y'_i| ≤ √(12 n / 11)`. -/
theorem magicVector_explicit (hμ : IsLaw μ) (hcoeff : ∀ v i, |coeff v i| ≤ 1) (y : Fin n → ℝ)
    {L : ℝ} (lam : ℝ) (hL : 0 < L)
    (hyp : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob μ (fun v => |linearSum (coeff v) y - lam| ≤ t) ≤ L * t) :
    ∃ y' : Fin n → ℤ,
      (∀ i, |y i - y' i| ≤ 1) ∧
      (∀ t : ℝ, Real.sqrt n ≤ t →
        prob μ (fun v => |linearSum (coeff v) (fun i => (y' i : ℝ)) - lam| ≤ t)
          ≤ 20 * L * t) ∧
      1 / 8 * coefficientLevy μ coeff y (Real.sqrt n) ≤ coefficientLevy μ coeff (fun i => (y' i : ℝ)) (Real.sqrt n) ∧
      |∑ i, y i - ∑ i, (y' i : ℝ)| ≤ Real.sqrt (12 * n / 11) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    obtain ⟨y', hy'⟩ : ∃ y' : Fin 0 → ℤ, (fun i => (y' i : ℝ)) = y :=
      ⟨fun i => ⌊y i⌋, funext fun i => i.elim0⟩
    refine ⟨y', fun i => i.elim0, ?_, ?_, ?_⟩
    · rw [hy']
      intro t ht
      have h0 : 0 ≤ L * t := mul_nonneg hL.le ((Real.sqrt_nonneg _).trans ht)
      have h1 := hyp t ht
      linarith
    · rw [hy']
      exact mul_le_of_le_one_left (coefficientLevy_nonneg hμ coeff y _) (by norm_num)
    · simp
  · obtain ⟨ω, h1, h2, h3⟩ := exists_good_rounding hμ hcoeff hn y hL lam hyp
    exact ⟨rnd y ω, fun i => abs_sub_rnd_le y ω i, h1, h2, Real.abs_le_sqrt h3.le⟩


#print axioms magicVector_explicit

end
end RareZero.Rounding
