module

public import Review.NearFair.PairlessSquare
public import Review.NearFair.CorankTwoElementary

@[expose] public section

/-!
# Theorem N: the actual near-fair corank-two probability

This endpoint includes the rank-event decomposition, the exact structured
first moment, its overlap estimate and the closed remainder bounds. Every
analytic ingredient is proved from the imported Tikhomirov development.
-/

namespace NearFair

open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic

noncomputable section

theorem prob_decompose_of_sub {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ)
    (E S : Ω → Prop) (hsub : ∀ ω, S ω → E ω) :
    prob μ E = prob μ S + prob μ (fun ω => E ω ∧ ¬S ω) := by
  classical
  unfold prob
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro ω _
  by_cases hs : S ω
  · have he := hsub ω hs
    simp [ind, hs, he]
  · by_cases he : E ω <;> simp [ind, hs, he]

theorem copy2Structured_forces_rank {n : ℕ} (W : Fin n → Fin n → Bool)
    (hW : copy2StructuredEvent n W) : (signMatrixRect W).rank + 2 ≤ n := by
  obtain ⟨l, hl⟩ := hW
  exact copy2SquareEvent_forces_rank_defect l W hl

/-- **Theorem N.** The constants and dimension threshold are uniform on a
fixed positive symmetric bias window. The first moment is the paper's
explicit polynomial-exponential expression, proved in
`copy2SquareFirstMoment_eq`. -/
theorem theoremN :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ N : ℕ, 4 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n))
            (fun W => (signMatrixRect W).rank + 2 ≤ n) - copy2SquareFirstMoment p n| ≤
          2 * ((49 : ℝ) / 50) ^ n * copy2SquareFirstMoment p n := by
  obtain ⟨wE, hwE, hwEcap, NE, helem⟩ := exists_elementary_remainder_bounds
  obtain ⟨wP, hwP, _, NP, _, hpairless⟩ := exists_pairless_square_bound
  obtain ⟨NS, hstructured⟩ := copy2Structured_uniform_exponential_error
  let w := min wE wP
  have hw : 0 < w := lt_min hwE hwP
  have hwcap : w ≤ 1 / 200 := (min_le_left _ _).trans hwEcap
  refine ⟨w, hw, hwcap, NE + NP + NS + 4, by omega, ?_⟩
  intro n hn p hp
  have hpE : |p - 1 / 2| ≤ wE := hp.trans (min_le_left _ _)
  have hpP : |p - 1 / 2| ≤ wP := hp.trans (min_le_right _ _)
  have hpS : |p - 1 / 2| ≤ 1 / 100 := hp.trans (hwcap.trans (by norm_num))
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hn4 : 4 ≤ n := by omega
  let μ := bernMat p (Fin n) (Fin n)
  let E := fun W : Fin n → Fin n → Bool => (signMatrixRect W).rank + 2 ≤ n
  let S := copy2StructuredEvent n
  let R := fun W => E W ∧ ¬S W
  let F := copy2SquareFirstMoment p n
  have hR0 : 0 ≤ prob μ R := (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).prob_nonneg R
  have hR : prob μ R ≤ 2 * ((49 : ℝ) / 200) ^ n := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have he := (helem m (by omega) p hpE).2
    have hP := hpairless n (by omega) p hpP
    subst n
    have h6 : ((6 : ℝ) / 25) ^ (m + 1) ≤ ((49 : ℝ) / 200) ^ (m + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    change prob μ R ≤ _
    change prob μ R ≤ _ at he
    calc prob μ R ≤ _ := he
         _ ≤ ((49 : ℝ) / 200) ^ (m + 1) + ((49 : ℝ) / 200) ^ (m + 1) := add_le_add hP h6
         _ = _ := by simp only [Nat.succ_eq_add_one]; ring
  have hF : 6 * ((1 : ℝ) / 4) ^ n ≤ F := copy2SquareFirstMoment_lower hn4 hp0 hp1
  have hF0 : 0 ≤ F := (by positivity : (0 : ℝ) ≤ 6 * ((1 : ℝ) / 4) ^ n).trans hF
  have hRrel : prob μ R ≤ ((49 : ℝ) / 50) ^ n * F := by
    have hmul := mul_le_mul_of_nonneg_left hF
      (by positivity : (0 : ℝ) ≤ ((49 : ℝ) / 50) ^ n)
    have he : ((49 : ℝ) / 50) ^ n * (6 * ((1 : ℝ) / 4) ^ n) =
        6 * ((49 : ℝ) / 200) ^ n := by
      rw [show (49 : ℝ) / 200 = (49 / 50) * (1 / 4) by norm_num, mul_pow]
      ring
    rw [he] at hmul
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 200) n]
  have hS := hstructured n (by omega) p hpS
  change |prob μ S - F| ≤ ((3 : ℝ) / 4) ^ n * F at hS
  have hsplit : prob μ E = prob μ S + prob μ R :=
    prob_decompose_of_sub μ E S copy2Structured_forces_rank
  have he : prob μ E - F = (prob μ S - F) + prob μ R := by rw [hsplit]; ring
  change |prob μ E - F| ≤ 2 * ((49 : ℝ) / 50) ^ n * F
  rw [he]
  calc
    _ ≤ |prob μ S - F| + |prob μ R| := abs_add_le _ _
    _ = |prob μ S - F| + prob μ R := by rw [abs_of_nonneg hR0]
    _ ≤ ((3 : ℝ) / 4) ^ n * F + ((49 : ℝ) / 50) ^ n * F := add_le_add hS hRrel
    _ ≤ ((49 : ℝ) / 50) ^ n * F + ((49 : ℝ) / 50) ^ n * F :=
      add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by norm_num) n) hF0) le_rfl
    _ = _ := by ring

end

end NearFair
