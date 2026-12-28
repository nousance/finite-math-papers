module

public import Review.Tikhomirov.Rounding.SmallBall
public import Review.Tikhomirov.Rounding.Lower
public import Review.Tikhomirov.Spv

@[expose] public section

/-!
# Lemma 5.3 (randomized rounding) and the vector `Y(p, x, L, s)`

Tikhomirov, Lemma 5.3 (TeX 1597-1613, proof TeX 1632-1781), without hypotheses:
`magicVector_holds : Statements.magicVector`, with the explicit constants
`C = 20` and `c = 1/8` (`magicVectorWith_holds`).

The proof follows the paper. The rounding `ỹ` of `y` is random with law
`rndW y` (`Round.lean`). Three events of the rounding outcome are bad:

1. some defect at a dyadic scale `2^k √n` is at least `8 L 2^k √n`
   (`SmallBall.lean`; probability at most `1/3`; the paper bounds it by `7/16`);
2. the escape for a centre `λ'` attaining `L(∑ b_i y_i, √n)` exceeds three
   quarters of that value (`Lower.lean`; probability at most `1/3`);
3. `(∑ y_i - ∑ ξ_i)² ≥ 12 n / 11` (`prob_sum_far_le`; probability at most
   `11/48`, by Chebyshev, the variance being at most `n/4`).

Since `1/3 + 1/3 + 11/48 = 43/48 < 1`, some outcome avoids all three
(`exists_good_rounding`), and its rounding has the four properties of the
lemma: `‖y - y'‖_∞ ≤ 1` (true for every outcome), the small-ball bound with
constant `20`, the lower bound for the concentration function with constant
`1/8`, and `|∑ y_i - ∑ y'_i| ≤ √(12n/11) ≤ 20 √n`.

The case `n = 0` (not excluded by the statement) is trivial and is treated
separately, because the scales `2^k √n` vanish.

Composing with `Spv.lean` gives the vector `Y(p, x, L, s)` of TeX 1785-1806:
`spvExists_holds : Statements.spvExists 20 (1/8)`.
-/

namespace Tikhomirov.Rounding

open Finset

noncomputable section

variable {n : ℕ}

/-- Chebyshev for the total rounding error (TeX 1773-1776): the event
`(∑ y_i - ∑ ξ_i)² ≥ 12 n / 11` has probability at most `11/48`. -/
theorem prob_sum_far_le (hn : 0 < n) (y : Fin n → ℝ) :
    prob (rndW y) (fun ω => 12 * (n : ℝ) / 11 ≤ (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2)
      ≤ 11 / 48 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha : (0 : ℝ) < 12 * n / 11 := by positivity
  have h := sum_rndW_sq_le y fun _ => true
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
theorem exists_good_rounding {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hn : 0 < n)
    (y : Fin n → ℝ) {L : ℝ} (hL : 0 < L) (lam : ℝ)
    (hyp : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ t) ≤ L * t) :
    ∃ ω : Fin n → Bool,
      (∀ t : ℝ, Real.sqrt n ≤ t →
        prob (bernVec p (Fin n)) (fun v => |bsum (fun i => (rnd y ω i : ℝ)) v - lam| ≤ t)
          ≤ 20 * L * t) ∧
      1 / 8 * bernLevy p y (Real.sqrt n)
        ≤ bernLevy p (fun i => (rnd y ω i : ℝ)) (Real.sqrt n) ∧
      (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2 < 12 * n / 11 := by
  have hp0' : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := by linarith
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨K, hK⟩ := exists_scale_bound hL hn
  obtain ⟨lam', hlam'⟩ := exists_levy_eq (bernVec p (Fin n)) (bsum y) (Real.sqrt n)
  have hQdef : bernLevy p y (Real.sqrt n)
      = prob (bernVec p (Fin n)) (fun v => |bsum y v - lam'| ≤ Real.sqrt n) := hlam'
  have hQpos : 0 < prob (bernVec p (Fin n)) (fun v => |bsum y v - lam'| ≤ Real.sqrt n) := by
    rw [← hQdef]
    exact lt_of_lt_of_le (pow_pos (by linarith) _)
      (one_sub_pow_le_bernLevy hp0' hp1' y hsq.le)
  have hB1 := prob_bad_scales_le hp0' hp1' hn y hL lam hyp K
  have hB2 := prob_escape_gt_le hp0' hp1' y lam' hQpos (expect_escape_le hp0' hp1' hn y lam')
  have hB3 := prob_sum_far_le hn y
  have hρ := isLaw_rndW y
  have hu1 := prob_or_le hρ.nonneg
    (fun ω => ∃ k ∈ range K,
      8 * L * (2 ^ k * Real.sqrt n) ≤ defect p y lam (2 ^ k * Real.sqrt n) ω)
    (fun ω =>
      3 / 4 * prob (bernVec p (Fin n)) (fun v => |bsum y v - lam'| ≤ Real.sqrt n)
          < escape p y lam' ω ∨
        12 * (n : ℝ) / 11 ≤ (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2)
  have hu2 := prob_or_le hρ.nonneg
    (fun ω =>
      3 / 4 * prob (bernVec p (Fin n)) (fun v => |bsum y v - lam'| ≤ Real.sqrt n)
        < escape p y lam' ω)
    (fun ω => 12 * (n : ℝ) / 11 ≤ (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2)
  obtain ⟨ω, hω⟩ := exists_not_of_prob_lt_one hρ
    (E := fun ω =>
      (∃ k ∈ range K,
        8 * L * (2 ^ k * Real.sqrt n) ≤ defect p y lam (2 ^ k * Real.sqrt n) ω) ∨
      (3 / 4 * prob (bernVec p (Fin n)) (fun v => |bsum y v - lam'| ≤ Real.sqrt n)
          < escape p y lam' ω ∨
        12 * (n : ℝ) / 11 ≤ (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2))
    (by linarith)
  have hω1 : ¬∃ k ∈ range K,
      8 * L * (2 ^ k * Real.sqrt n) ≤ defect p y lam (2 ^ k * Real.sqrt n) ω :=
    fun h => hω (Or.inl h)
  have hω2 : ¬(3 / 4 * prob (bernVec p (Fin n)) (fun v => |bsum y v - lam'| ≤ Real.sqrt n)
      < escape p y lam' ω) := fun h => hω (Or.inr (Or.inl h))
  have hω3 : ¬(12 * (n : ℝ) / 11 ≤ (∑ i, y i - ∑ i, (rnd y ω i : ℝ)) ^ 2) :=
    fun h => hω (Or.inr (Or.inr h))
  refine ⟨ω, ?_, ?_, not_le.mp hω3⟩
  · exact smallBall_of_good hp0' hp1' hn y hL.le lam hyp ω
      (good_of_not_bad hp0' hp1' y lam hK ω hω1)
  · rw [hQdef]
    exact levy_rnd_ge hp0' hp1' y lam' ω (not_lt.mp hω2)

/-- **Lemma 5.3** (TeX 1597-1613) with explicit constants and the paper's
bound for the sums (TeX 1775-1776): there is `y' ∈ ℤⁿ` with `‖y - y'‖_∞ ≤ 1`,
`P{|∑ b_i y'_i - λ| ≤ t} ≤ 20 L t` for all `t ≥ √n`,
`L(∑ b_i y'_i, √n) ≥ (1/8) L(∑ b_i y_i, √n)` and
`|∑ y_i - ∑ y'_i| ≤ √(12 n / 11)`. -/
theorem magicVector_explicit (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (y : Fin n → ℝ)
    {L : ℝ} (lam : ℝ) (hL : 0 < L)
    (hyp : ∀ t : ℝ, Real.sqrt n ≤ t →
      prob (bernVec p (Fin n)) (fun v => |bsum y v - lam| ≤ t) ≤ L * t) :
    ∃ y' : Fin n → ℤ,
      (∀ i, |y i - y' i| ≤ 1) ∧
      (∀ t : ℝ, Real.sqrt n ≤ t →
        prob (bernVec p (Fin n)) (fun v => |bsum (fun i => (y' i : ℝ)) v - lam| ≤ t)
          ≤ 20 * L * t) ∧
      1 / 8 * bernLevy p y (Real.sqrt n) ≤ bernLevy p (fun i => (y' i : ℝ)) (Real.sqrt n) ∧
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
      exact mul_le_of_le_one_left (bernLevy_nonneg hp0.le (by linarith) y _) (by norm_num)
    · simp
  · obtain ⟨ω, h1, h2, h3⟩ := exists_good_rounding hp0 hp1 hn y hL lam hyp
    exact ⟨rnd y ω, fun i => abs_sub_rnd_le y ω i, h1, h2, Real.abs_le_sqrt h3.le⟩

/-- **Lemma 5.3** (TeX 1597-1613) with `C = 20` and `c = 1/8`. -/
theorem magicVectorWith_holds : Statements.magicVectorWith 20 (1 / 8) := by
  intro n p hp0 hp1 y L lam hL hyp
  obtain ⟨y', h1, h2, h3, h4⟩ := magicVector_explicit n hp0 hp1 y lam hL hyp
  refine ⟨y', h1, h2, h3, h4.trans ?_⟩
  rw [Real.sqrt_le_iff]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt hn]
  calc 12 * (n : ℝ) / 11 ≤ 400 * n := by linarith
    _ = 20 ^ 2 * n := by norm_num

/-- **Lemma 5.3** (TeX 1597-1613): the universal constants exist. -/
theorem magicVector_holds : Statements.magicVector :=
  ⟨20, 1 / 8, by norm_num, by norm_num, magicVectorWith_holds⟩

/-- **The vector `Y(p, x, L, s)`** (TeX 1785-1806) exists, with the four
properties (a)–(d) of TeX 1790-1804 for `C_{5.3} = 20`, `c_{5.3} = 1/8`. -/
theorem spvExists_holds : Statements.spvExists 20 (1 / 8) :=
  spvExists_of_magicVectorWith (by norm_num) magicVectorWith_holds

end

end Tikhomirov.Rounding
