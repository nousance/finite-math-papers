module

public import Review.NearFair.ThirdDefinitions
public import Review.NearFair.Analytic.ThetaInjectivity

@[expose] public section

/-!
# Closed Bonferroni error through the third structured scale

The actual union includes the elementary, copy-four, copy-six and theta
families, on rows and columns. All distinct canonical labels are compared
through their genuine real relation spaces.
-/

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem thetaPattern_inter_le {n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) (l l' : ThetaLabel n) (hne : l ≠ l') :
    columnMass p (fun x => thetaLabelPattern l x ∧ thetaLabelPattern l' x) ≤ h ^ 3 := by
  have himp (x : Fin n → Bool) (hx : thetaLabelPattern l x ∧ thetaLabelPattern l' x) :=
    And.intro (thetaPattern_relations l x hx.1) (thetaPattern_relations l' x hx.2)
  apply (prob_mono (isLaw_bernVec hp0 hp1 (Fin n)).nonneg himp).trans
  apply twoRelation_inter_mass_le hp0 hp1 hh hh1 hp hpc
    (thetaRelations l) (thetaRelations l') (thetaRelations_independent l) (thetaRelations_independent l')
  rw [thetaRelations_space, thetaRelations_space]
  exact fun he => hne (FiniteMath.NearFair.Analytic.thetaSpace_injective he)

theorem secondPattern_six_inter_le {n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) (l : SecondLabel n) (c : CopyCircuitLabel n 5) :
    columnMass p (fun x => secondPattern l x ∧ copyCircuitPattern c x) ≤ h ^ 3 := by
  cases l with
  | inl l => exact copy2_copyCircuit_inter_le (by decide) hp0 hp1 hh hh1 hp hpc l c
  | inr l =>
      exact copyCircuitPattern_inter_different_sizes_le (by decide) (by decide)
        hp0 hp1 hh hh1 hp hpc l c

theorem secondPattern_theta_inter_le {n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) (l : SecondLabel n) (t : ThetaLabel n) :
    columnMass p (fun x => secondPattern l x ∧ thetaLabelPattern t x) ≤ h ^ 3 := by
  cases l with
  | inl l => exact copy2_theta_inter_le hp0 hp1 hh hh1 hp hpc l t
  | inr l => exact copyCircuit_theta_inter_le hp0 hp1 hh hh1 hp hpc l t

theorem thirdPattern_inter_le {n : ℕ} {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h)
    (l l' : ThirdLabel n) (hne : l ≠ l') :
    columnMass p (fun x => thirdPattern l x ∧ thirdPattern l' x) ≤ h ^ 3 := by
  rcases l with l | (l | l) <;> rcases l' with l' | (l' | l')
  · exact secondPattern_inter_le hp0 hp1 hh hh1 hp hpc l l'
      (fun he => hne (congrArg Sum.inl he))
  · exact secondPattern_six_inter_le hp0 hp1 hh hh1 hp hpc l l'
  · exact secondPattern_theta_inter_le hp0 hp1 hh hh1 hp hpc l l'
  · exact (le_of_eq (prob_congr _ (fun _ => and_comm))).trans
      (secondPattern_six_inter_le hp0 hp1 hh hh1 hp hpc l' l)
  · exact copyCircuitPattern_inter_le (by decide) hp0 hp1 hh hh1 hp hpc l l'
      (fun he => hne (congrArg (fun c => Sum.inr (Sum.inl c)) he))
  · exact copyCircuit_theta_inter_le hp0 hp1 hh hh1 hp hpc l l'
  · exact (le_of_eq (prob_congr _ (fun _ => and_comm))).trans
      (secondPattern_theta_inter_le hp0 hp1 hh hh1 hp hpc l' l)
  · exact (le_of_eq (prob_congr _ (fun _ => and_comm))).trans
      (copyCircuit_theta_inter_le hp0 hp1 hh hh1 hp hpc l' l)
  · exact thetaPattern_inter_le hp0 hp1 hh hh1 hp hpc l l'
      (fun he => hne (congrArg (fun t => Sum.inr (Sum.inr t)) he))

theorem thirdStructured_probability_error {n : ℕ} (hn : 4 ≤ n) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    |prob (bernMat p (Fin n) (Fin n)) (thirdStructuredEvent n) -
      (copy2SquareFirstMoment p n + secondSquareFirstMoment p n + thirdSquareFirstMoment p n)| ≤
      4194304 * (n : ℝ) ^ 16 * h ^ (3 * n) := by
  have hb := twoSidedUnion_probability_error hn hp0 hp1 hh hh1 hp hpc
    (thirdPattern (n := n)) thirdRelations thirdRelations_independent
    thirdPattern_relations (thirdPattern_inter_le hp0 hp1 hh hh1 hp hpc)
  rw [thirdFirstMoment_eq] at hb
  apply hb.trans
  have hc := card_thirdLabel_le (n := n) (by omega)
  have hc2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (Fintype.card (ThirdLabel n) : ℝ))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) 2
  have he : (2 * (1024 * (n : ℝ) ^ 8)) ^ 2 = 4194304 * (n : ℝ) ^ 16 := by ring
  rw [he] at hc2
  exact mul_le_mul_of_nonneg_right hc2 (pow_nonneg hh _)

theorem thirdStructured_probability_error_near_fair {n : ℕ} (hn : 4 ≤ n)
    {p : ℝ} (hp : |p - 1 / 2| ≤ 1 / 100) :
    |prob (bernMat p (Fin n) (Fin n)) (thirdStructuredEvent n) -
      (copy2SquareFirstMoment p n + secondSquareFirstMoment p n + thirdSquareFirstMoment p n)| ≤
      4194304 * (n : ℝ) ^ 16 * (132651 / 1000000 : ℝ) ^ n := by
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hb := thirdStructured_probability_error (h := 51 / 100) hn hp0 hp1
    (by norm_num) (by norm_num) (by linarith [(abs_le.mp hp).2])
    (by linarith [(abs_le.mp hp).1])
  norm_num [pow_mul] at hb
  exact hb

/-- All canonical motifs through the third scale have a fully checked
union approximation, uniform on the fixed one-percent bias window. -/
theorem thirdStructured_uniform_exponential_error :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ 1 / 100 →
      |prob (bernMat p (Fin n) (Fin n)) (thirdStructuredEvent n) -
        (copy2SquareFirstMoment p n + secondSquareFirstMoment p n + thirdSquareFirstMoment p n)| ≤
        (14 / 100 : ℝ) ^ n := by
  obtain ⟨N, hN⟩ := exists_polynomial_geometric_bound
    (a := (132651 / 1000000 : ℝ)) (b := (14 / 100 : ℝ)) (B := (4194304 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 16
  refine ⟨max 4 N, fun n hn p hp => ?_⟩
  exact (thirdStructured_probability_error_near_fair (le_of_max_le_left hn) hp).trans
    (hN n (le_of_max_le_right hn))

theorem thirdRank_probability_lower {n : ℕ} (hn : 4 ≤ n) {p h : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    copy2SquareFirstMoment p n + secondSquareFirstMoment p n + thirdSquareFirstMoment p n -
        4194304 * (n : ℝ) ^ 16 * h ^ (3 * n) ≤
      prob (bernMat p (Fin n) (Fin n)) (fun M => (signMatrixRect M).rank + 2 ≤ n) := by
  have he := thirdStructured_probability_error hn hp0 hp1 hh hh1 hp hpc
  have hm := prob_mono (isLaw_bernMat hp0 hp1 (Fin n) (Fin n)).nonneg
    (thirdStructuredEvent_forces_rank_defect (n := n))
  linarith [(abs_le.mp he).1]

end

end NearFair
