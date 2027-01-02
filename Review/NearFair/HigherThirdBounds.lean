module

public import Review.NearFair.HigherThirdUnion

@[expose] public section

namespace NearFair

open Finset Matrix Tikhomirov
open scoped Classical

noncomputable section

theorem card_partitionThetaLabel_le (n a : ℕ) :
    (Fintype.card (PartitionThetaLabel n a) : ℝ) ≤
      480 * (2 : ℝ) ^ a * (n : ℝ) ^ (2 * a + 6) := by
  have hcopy : (Fintype.card (CopyLevelLabel n a) : ℝ) ≤
      (2 : ℝ) ^ a * (n : ℝ) ^ (2 * a) := by exact_mod_cast card_copyLevelLabel_le n a
  have hchoose : ((n - a).choose 6 : ℝ) ≤ (n : ℝ) ^ 6 := by
    have hb : ((n - a).choose 6 : ℝ) ≤ ((n - a : ℕ) : ℝ) ^ 6 := by
      exact_mod_cast Nat.choose_le_pow (n - a) 6
    exact hb.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n a) _)
  rw [card_partitionThetaLabel]
  push_cast
  have hb := mul_le_mul hcopy (mul_le_mul_of_nonneg_left hchoose (by norm_num : (0 : ℝ) ≤ 480))
    (by positivity : 0 ≤ 480 * ((n - a).choose 6 : ℝ)) (by positivity)
  refine hb.trans_eq ?_
  rw [pow_add]
  ring

theorem card_higherThirdLabel_le {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (Fintype.card (HigherThirdLabel n k) : ℝ) ≤
      (2 : ℝ) ^ (k + 8) * (n : ℝ) ^ (2 * k + 4) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsecond := card_higherSecondLabel_le (n := n) hn (show 1 ≤ k by omega)
  have hsecond' : (Fintype.card (HigherSecondLabel n k) : ℝ) ≤
      (2 : ℝ) ^ (k + 3) * (n : ℝ) ^ (2 * k + 4) := hsecond.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn' (by omega)) (by positivity))
  have hcircuit := card_partitionCircuitLabel_le n (k - 1) 5
  have he1 : k - 1 + 5 = k + 4 := by omega
  have he2 : 2 * (k - 1) + (5 + 1) = 2 * k + 4 := by omega
  rw [he1, he2] at hcircuit
  have htheta := card_partitionThetaLabel_le n (k - 2)
  have ht_exp : 2 * (k - 2) + 6 = 2 * k + 2 := by omega
  rw [ht_exp] at htheta
  have htheta' : (Fintype.card (PartitionThetaLabel n (k - 2)) : ℝ) ≤
      480 * (2 : ℝ) ^ (k - 2) * (n : ℝ) ^ (2 * k + 4) := htheta.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn' (by omega)) (by positivity))
  have hcoef : (2 : ℝ) ^ (k + 3) + (2 : ℝ) ^ (k + 4) + 480 * (2 : ℝ) ^ (k - 2) ≤
      (2 : ℝ) ^ (k + 8) := by
    have he : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2) * 4 := by
      have he' := pow_add (2 : ℝ) (k - 2) 2
      rw [Nat.sub_add_cancel hk] at he'
      norm_num at he'
      exact he'
    simp only [pow_add]
    rw [he]
    norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k - 2)]
  have hb := add_le_add hsecond' (add_le_add hcircuit htheta')
  simp only [Fintype.card_sum, Nat.cast_add] at hb ⊢
  have hm := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (n : ℝ) ^ (2 * k + 4))
  exact hb.trans (by simpa only [add_mul, add_assoc] using hm)

theorem higherThirdStructured_probability_error {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n)
    {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hp : p ≤ h) (hpc : 1 - p ≤ h) :
    |prob (bernMat p (Fin n) (Fin n)) (higherThirdStructuredEvent n k) -
      (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
        higherThirdSquareFirstMoment p n k)| ≤
      (2 : ℝ) ^ (2 * k + 18) * (n : ℝ) ^ (4 * k + 8) * h ^ ((k + 1) * n) := by
  have hb := higherThirdStructured_probability_error_card hk hn hp0 hp1 hh hh1 hp hpc
  have hc := card_higherThirdLabel_le (n := n) (k := k) (by omega) hk
  have hc2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (Fintype.card (HigherThirdLabel n k) : ℝ))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) 2
  have he : (2 * ((2 : ℝ) ^ (k + 8) * (n : ℝ) ^ (2 * k + 4))) ^ 2 =
      (2 : ℝ) ^ (2 * k + 18) * (n : ℝ) ^ (4 * k + 8) := by
    simp only [mul_pow, ← pow_mul]
    rw [← mul_assoc, ← pow_add]
    congr 1 <;> congr 1 <;> omega
  rw [he] at hc2
  exact hb.trans (mul_le_mul_of_nonneg_right hc2 (pow_nonneg hh _))

theorem higherThirdStructured_uniform_exponential_error {k : ℕ} (hk : 2 ≤ k) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        |prob (bernMat p (Fin n) (Fin n)) (higherThirdStructuredEvent n k) -
          (copyLevelSquareFirstMoment p n k + higherSecondSquareFirstMoment p n k +
            higherThirdSquareFirstMoment p n k)| ≤
          ((9 / 8 : ℝ) * (1 / 2) ^ (k + 1)) ^ n := by
  obtain ⟨w, hw, hwmax, hbase⟩ := exists_higherMotif_bias_window k
  have hpos : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  obtain ⟨N, hN⟩ := exists_polynomial_geometric_bound
    (a := (17 / 16 : ℝ) * (1 / 2) ^ (k + 1))
    (b := (9 / 8 : ℝ) * (1 / 2) ^ (k + 1))
    (B := (2 : ℝ) ^ (2 * k + 18))
    (by positivity) (by nlinarith) (by positivity) (4 * k + 8)
  refine ⟨w, hw, hwmax, max (2 * k) N, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hh : (0 : ℝ) ≤ 1 / 2 + w := by linarith
  have hh1 : (1 / 2 : ℝ) + w ≤ 1 := by linarith
  have hph : p ≤ (1 / 2 : ℝ) + w := by linarith [(abs_le.mp hp).2]
  have hqh : 1 - p ≤ (1 / 2 : ℝ) + w := by linarith [(abs_le.mp hp).1]
  have hb := higherThirdStructured_probability_error hk (le_of_max_le_left hn)
    hp0 hp1 hh hh1 hph hqh
  rw [pow_mul] at hb
  have hpow := pow_le_pow_left₀ (pow_nonneg hh _) hbase n
  exact hb.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans
    (hN n (le_of_max_le_right hn)))

end

end NearFair
