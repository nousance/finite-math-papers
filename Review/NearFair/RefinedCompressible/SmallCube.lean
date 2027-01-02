module
public import Review.NearFair.RefinedCompressible.BalancedProbability
public import Review.NearFair.Analytic.UnequalCube
@[expose] public section
namespace NearFair.RefinedCompressible
open Finset Tikhomirov FiniteMath.NearFair.Analytic
noncomputable section

def SmallCube {b n : ℕ} (d : ℕ) (W : Fin b → Fin n → Bool) : Prop :=
  ∃ A : Finset (Fin b → Bool), A.card ≤ d ∧ columnEvent (fun x => x ∈ A) W

theorem prob_smallCube_le {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hph : p ≤ h) (hqh : 1 - p ≤ h) (b n d : ℕ) :
    prob (bernMat p (Fin b) (Fin n)) (SmallCube d) ≤
      (2 : ℝ) ^ (2 ^ b) * ((d : ℝ) * h ^ b) ^ n := by
  classical
  have hh : 0 ≤ h := hp0.trans hph
  have hlaw := isLaw_bernMat hp0 hp1 (Fin b) (Fin n)
  have hpoint (A : Finset (Fin b → Bool)) :
      prob (bernMat p (Fin b) (Fin n)) (fun W => A.card ≤ d ∧ columnEvent (fun x => x ∈ A) W) ≤
        ((d : ℝ) * h ^ b) ^ n := by
    by_cases hA : A.card ≤ d
    · have hm : columnMass p (fun x => x ∈ A) ≤ (d : ℝ) * h ^ b := by
        calc columnMass p (fun x => x ∈ A) ≤ (A.card : ℝ) * h ^ b := by
              simpa using columnMass_le_card_mul_pow hp0 hp1 hph hqh (fun x => x ∈ A)
          _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) (pow_nonneg hh b)
      have he := (prob_mono hlaw.nonneg
        (fun W (h : A.card ≤ d ∧ columnEvent (fun x => x ∈ A) W) => h.2)).trans_eq
        (prob_columnEvent (κ := Fin n) p (fun x => x ∈ A))
      exact he.trans (by
        simp only [Fintype.card_fin]
        exact pow_le_pow_left₀ (prob_nonneg (isLaw_bernVec hp0 hp1 _).nonneg _) hm n)
    · simpa [prob, ind, hA] using pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hh b)) n
  calc prob (bernMat p (Fin b) (Fin n)) (SmallCube d)
      ≤ ∑ A : Finset (Fin b → Bool), prob (bernMat p (Fin b) (Fin n))
        (fun W => A.card ≤ d ∧ columnEvent (fun x => x ∈ A) W) := by
          change prob _ (fun W => ∃ A : Finset (Fin b → Bool), A.card ≤ d ∧ columnEvent (fun x => x ∈ A) W) ≤ _
          simpa using prob_exists_le hlaw.nonneg (univ : Finset (Finset (Fin b → Bool)))
            (fun A W => A.card ≤ d ∧ columnEvent (fun x => x ∈ A) W)
    _ ≤ ∑ _A : Finset (Fin b → Bool), ((d : ℝ) * h ^ b) ^ n := sum_le_sum fun A _ => hpoint A
    _ = _ := by simp

theorem quarter_cube_rate {b : ℕ} (hb0 : 2 ≤ b) (hb8 : b ≤ 8) :
    (2 : ℝ) ^ (b - 2) * ((501 : ℝ) / 1000) ^ b ≤ (51 : ℝ) / 200 := by
  have hb : b - 2 + 2 = b := by omega
  have he : (2 : ℝ) ^ (b - 2) * ((501 : ℝ) / 1000) ^ b =
      (1 / 4 : ℝ) * ((501 : ℝ) / 500) ^ b := by
    have hpow : (2 : ℝ) ^ b = (2 : ℝ) ^ (b - 2) * 4 := by rw [← hb, pow_add]; norm_num
    have ht : (501 : ℝ) / 500 = 2 * (501 / 1000) := by norm_num
    rw [ht, mul_pow, hpow]
    ring
  rw [he]
  have hp := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 501 / 500) hb8) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  exact hp.trans (by norm_num)

theorem prob_unequal_relation_le {p : ℝ} (hp0 : (499 : ℝ) / 1000 ≤ p)
    (hp1 : p ≤ (501 : ℝ) / 1000) (b n : ℕ) (hb8 : b ≤ 8) :
    prob (bernMat p (Fin b) (Fin n)) HasUnequalMagnitudeRelation ≤
      (2 : ℝ) ^ 256 * ((51 : ℝ) / 200) ^ n := by
  classical
  have hp0' : 0 ≤ p := by linarith
  have hp1' : p ≤ 1 := by linarith
  by_cases hb2 : 2 ≤ b
  · have hsub : ∀ W : Fin b → Fin n → Bool, HasUnequalMagnitudeRelation W → SmallCube (2 ^ (b - 2)) W := by
      intro W hW
      exact unequal_relation_small_cube W hW
    have hu := (prob_mono (isLaw_bernMat hp0' hp1' _ _).nonneg hsub).trans
      (prob_smallCube_le hp0' hp1' hp1 (by linarith) b n (2 ^ (b - 2)))
    have hcount : (2 : ℝ) ^ (2 ^ b) ≤ (2 : ℝ) ^ 256 := by
      apply pow_le_pow_right₀ (by norm_num)
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hb8).trans_eq (by norm_num)
    norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hu
    exact hu.trans (mul_le_mul hcount
      (pow_le_pow_left₀ (by positivity) (quarter_cube_rate hb2 hb8) n)
      (by positivity) (by positivity))
  · have hnone (W : Fin b → Fin n → Bool) : ¬HasUnequalMagnitudeRelation W := by
      rintro ⟨a, _, i, j, _, _, hij⟩
      have hne : i ≠ j := by intro h; exact hij (by rw [h])
      have hc : ({i, j} : Finset (Fin b)).card ≤ (univ : Finset (Fin b)).card := card_le_card (subset_univ _)
      simp only [card_univ, Fintype.card_fin, card_pair hne] at hc
      omega
    simp only [prob, ind_of_not (hnone _), mul_zero, sum_const_zero]
    positivity

end
end NearFair.RefinedCompressible
