module
public import Review.NearFair.General.LeadingInduction
public import Review.NearFair.CopyPartitionNonempty
@[expose] public section
namespace NearFair.General
open Finset Matrix Tikhomirov
open FiniteMath.NearFair.Analytic
noncomputable section

/-- The near-fair leading theorem at every fixed corank at least two.
The probability and first moment are the actual matrix and canonical-label
quantities. All analytic estimates and the induction are discharged. -/
theorem theoremN_all_k {k : ℕ} (hk : 2 ≤ k) :
    ∃ w C ρ : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |R p k n - copyLevelSquareFirstMoment p n k| ≤
          C * ρ ^ n * copyLevelSquareFirstMoment p n k := by
  obtain ⟨r, hr, hrs, wO, C, hwO, hwOc, hC, NO, hO⟩ := strictRate_outside_all_k hk
  obtain ⟨wS, hwS, _, NS, hS⟩ := copyLevelStructured_uniform_exponential_error hk
  let t : ℝ := (1 / 2 : ℝ) ^ k
  have ht : 0 < t := by dsimp [t]; positivity
  have hrt : 0 < r / t := div_pos hr ht
  have hrt1 : r / t < 1 := (div_lt_one ht).mpr hrs
  let ρ := max (3 / 4 : ℝ) (r / t)
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ1 : ρ < 1 := max_lt (by norm_num) hrt1
  refine ⟨min wO wS, C + 1, ρ, lt_min hwO hwS,
    (min_le_left _ _).trans hwOc, by linarith, hρ, hρ1, NO + NS + k + 1, ?_⟩
  intro n hn p hp
  have hpO := hp.trans (min_le_left wO wS)
  have hpS := hp.trans (min_le_right wO wS)
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hpO).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hpO).2]
  have hFo := copyLevelSquareFirstMoment_nonneg (n := n) (k := k) hp0 hp1
  have hFlow := copyLevelSquareFirstMoment_lower (k := k) (n := n) (by omega) hp0 hp1
  have hFbase : t ^ n ≤ copyLevelSquareFirstMoment p n k := by
    have he : t ^ n = (1 / 2 : ℝ) ^ (k * n) := (pow_mul _ _ _).symm
    rw [he]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k * n)]
  have hO0 : 0 ≤ OutsideProbability p k n :=
    (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).prob_nonneg _
  have hOb := hO n (by omega) p hpO
  have hSb := hS n (by omega) p hpS
  have hratio : r ^ n = (r / t) ^ n * t ^ n := by
    rw [← mul_pow, div_mul_cancel₀ r ht.ne']
  have hOrel : OutsideProbability p k n ≤ C * ρ ^ n * copyLevelSquareFirstMoment p n k := by
    calc
      OutsideProbability p k n ≤ C * r ^ n := hOb
      _ = C * (r / t) ^ n * t ^ n := by rw [hratio]; ring
      _ ≤ C * ρ ^ n * copyLevelSquareFirstMoment p n k :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hrt.le (le_max_right _ _) n) hC.le) hFbase
          (pow_nonneg ht.le n) (by positivity)
  have hSrel : |prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k) -
      copyLevelSquareFirstMoment p n k| ≤ ρ ^ n * copyLevelSquareFirstMoment p n k :=
    hSb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) n) hFo)
  have htri : |R p k n - copyLevelSquareFirstMoment p n k| ≤
      |prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k) -
        copyLevelSquareFirstMoment p n k| + OutsideProbability p k n := by
    rw [R_eq_structured_add_outside hp0 hp1]
    calc
      _ = |(prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k) -
          copyLevelSquareFirstMoment p n k) + OutsideProbability p k n| := by congr 1; ring
      _ ≤ _ := by
        simpa only [abs_of_nonneg hO0] using
          (abs_add_le (prob (bernMat p (Fin n) (Fin n)) (copyLevelStructuredEvent n k) -
            copyLevelSquareFirstMoment p n k) (OutsideProbability p k n))
  exact (htri.trans (add_le_add hSrel hOrel)).trans_eq (by ring)

end
end NearFair.General
