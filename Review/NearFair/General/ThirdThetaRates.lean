module

public import Review.NearFair.General.ThirdThetaProbability

@[expose] public section

namespace NearFair.General
open Tikhomirov Matrix Finset
open FiniteMath.NearFair.Analytic
noncomputable section

def SquareThetaRetained {n : ℕ} (W : Fin n → Fin n → Bool) : Prop :=
  ∃ m : ℕ, ∃ he : n = m + 2,
    ThetaRetainedRemainder (fun i j => W (Fin.cast he.symm i) j)

theorem squareThetaRetained_eq {m : ℕ} :
    (SquareThetaRetained (n := m + 2)) = ThetaRetainedRemainder := by
  funext W
  apply propext
  constructor
  · rintro ⟨t, he, hW⟩
    have ht : t = m := by omega
    subst t
    exact hW
  · intro hW
    exact ⟨m, rfl, hW⟩

theorem uniformExp_thetaRetainedRemainder (hR : CircuitRowRate {4, 6} 2 (7 / 25)) :
    UniformExp (fun n p => prob (bernMat p (Fin n) (Fin n)) SquareThetaRetained) (73 / 1000) := by
  obtain ⟨wR, C, hwR, hwRc, hC, NR, hR⟩ := hR
  obtain ⟨NP, hpoly⟩ := exists_polynomial_geometric_bound
    (a := (29 : ℝ) / 400) (b := (73 : ℝ) / 1000) (B := 480 * C)
    (by norm_num) (by norm_num) (by positivity) 6
  refine ⟨min wR (1 / 1000), 1, lt_min hwR (by norm_num),
    (min_le_left _ _).trans hwRc, by norm_num, NR + NP + 2, ?_⟩
  intro n hn p hp
  have hpR := hp.trans (min_le_left wR (1 / 1000))
  have hpnum := hp.trans (min_le_right wR (1 / 1000))
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hpnum).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hpnum).2]
  have hph : p ≤ (501 : ℝ) / 1000 := by linarith [(abs_le.mp hpnum).2]
  have hqh : 1 - p ≤ (501 : ℝ) / 1000 := by linarith [(abs_le.mp hpnum).1]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
  have hn' : n = m + 2 := by omega
  clear hm
  subst n
  dsimp only
  rw [squareThetaRetained_eq]
  have hR' := hR (m + 2) (by omega) p hpR
  change prob (bernMat p (Fin m) (Fin (m + 2))) ThirdRectangularEvent ≤
    C * ((7 : ℝ) / 25) ^ (m + 2) at hR'
  have h0 := prob_thetaRetainedRemainder_le (m := m) (n := m + 2)
    hp0 hp1 (by norm_num : (0 : ℝ) ≤ 501 / 1000) hph hqh
  have h1 := mul_le_mul_of_nonneg_left hR'
    (show 0 ≤ 480 * ((m : ℝ) + 2) ^ 6 * (((501 : ℝ) / 1000) ^ 2) ^ (m + 2) by positivity)
  have hbase : ((501 : ℝ) / 1000) ^ 2 * (7 / 25) ≤ 29 / 400 := by norm_num
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase (m + 2))
    (show 0 ≤ 480 * C * ((m : ℝ) + 2) ^ 6 by positivity)
  have hP := hpoly (m + 2) (by omega)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hP
  simp only [one_mul]
  calc _ ≤ _ := h0.trans h1
       _ = 480 * C * ((m : ℝ) + 2) ^ 6 *
         (((501 : ℝ) / 1000) ^ 2 * (7 / 25)) ^ (m + 2) := by
           rw [mul_pow (((501 : ℝ) / 1000) ^ 2) (7 / 25)]; ring
       _ ≤ _ := h2
       _ ≤ _ := hP

theorem uniformExp_theta_rankThree_of_rectangular (hR : CircuitRowRate {4, 6} 2 (7 / 25)) :
    UniformExp (fun n p => prob (bernMat p (Fin n) (Fin n)) ThetaRankThreeRows) (73 / 1000) := by
  have h4 := uniformExp_thetaIndependentCircuit (Or.inl rfl : 4 = 4 ∨ 4 = 6)
  have h6 := uniformExp_thetaIndependentCircuit (Or.inr rfl : 6 = 4 ∨ 6 = 6)
  have hret := uniformExp_thetaRetainedRemainder hR
  have h46 := uniformExp_add (by norm_num : (0 : ℝ) ≤ 73 / 1000)
    (by norm_num : (0 : ℝ) ≤ 73 / 1000) h4 h6
  rw [max_self] at h46
  have hsum := uniformExp_add (by norm_num : (0 : ℝ) ≤ 73 / 1000)
    (by norm_num : (0 : ℝ) ≤ 73 / 1000) h46 hret
  rw [max_self] at hsum
  apply uniformExp_of_le (w₀ := 1 / 200) (N₀ := 2) (by norm_num) _ hsum
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hn' : n = m + 2 := by omega
  clear hm
  subst n
  rw [squareThetaRetained_eq]
  exact prob_theta_rankThree_decomposition hp0 hp1

theorem uniformExp_pairless_rankThree_of_rectangular
    (hR : CircuitRowRate {4, 6} 2 (7 / 25)) :
    UniformExp (fun n p => prob (bernMat p (Fin n) (Fin n))
      (PairlessRankDefect 3)) (73 / 1000) := by
  have hwide := uniformExp_wide_noTheta_of_rectangular (a := 1) (by norm_num) hR
  have hno := uniformExp_rankThree_noTheta_of_wide hwide
  have htheta := uniformExp_theta_rankThree_of_rectangular hR
  have htwice := uniformExp_add (by norm_num : (0 : ℝ) ≤ 73 / 1000)
    (by norm_num : (0 : ℝ) ≤ 73 / 1000) htheta htheta
  rw [max_self] at htwice
  have hsum := uniformExp_add (by norm_num : (0 : ℝ) ≤ 73 / 1000)
    (by norm_num : (0 : ℝ) ≤ 73 / 1000) htwice hno
  rw [max_self] at hsum
  apply uniformExp_of_le (w₀ := 1 / 200) (N₀ := 0) (by norm_num) _ hsum
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  simpa only [two_mul] using prob_rankThree_theta_split (n := n) hp0 hp1

end
end NearFair.General
