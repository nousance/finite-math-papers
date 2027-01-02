module
public import Review.NearFair.RefinedCompressible.IndependentHead
public import Review.NearFair.RefinedCompressible.SmallSubsets
public import Review.NearFair.RefinedCompressible.SmallCube
public import Review.NearFair.RefinedCompressible.HeadCases
@[expose] public section
namespace NearFair.RefinedCompressible
open Finset Tikhomirov FiniteMath.NearFair.Analytic
noncomputable section

theorem exists_independent_heads_bound :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 1000 ∧ ∀ M : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, M + 2 ≤ n → ∀ p : ℝ,
        1 / 2 - w ≤ p → p ≤ 1 / 2 →
        prob (bernMat p (Fin (n - 1)) (Fin n))
          (fun W => ∃ S, S.card < M ∧ IndependentHead S W) ≤
            C * (n : ℝ) ^ M * ((137 : ℝ) / 500) ^ n := by
  obtain ⟨w, hw, hw1000, hpoint⟩ := exists_independentHead_bound
  refine ⟨w, hw, hw1000, ?_⟩
  intro M
  obtain ⟨C₀, hC₀, hpoint⟩ := hpoint M
  let C := ((M : ℝ) + 1) * C₀ * (2 : ℝ) ^ (2 ^ M)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n hn p hpw hp1
  have hp0 : 0 ≤ p := by linarith
  have hpone : p ≤ 1 := by linarith
  have h := prob_smallSubsets_exists_le hp0 hpone
    (show 0 ≤ C₀ * (2 : ℝ) ^ (2 ^ M) * ((137 : ℝ) / 500) ^ n by positivity)
    IndependentHead (fun S hS => hpoint n hn S hS p hpw hp1)
  have he : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n))
  rw [he] at h
  refine h.trans ?_
  dsimp [C]
  have hm : (M : ℝ) ≤ M + 1 := by linarith
  have ht := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ C₀ * (2 : ℝ) ^ (2 ^ M) * (n : ℝ) ^ M * ((137 : ℝ) / 500) ^ n by positivity)
  nlinarith only [ht]

theorem prob_unequal_heads_le {p : ℝ} (hp0 : (499 : ℝ) / 1000 ≤ p)
    (hp1 : p ≤ (501 : ℝ) / 1000) {M n : ℕ} (hM : M ≤ 9) (hn : 1 ≤ n) :
    prob (bernMat p (Fin (n - 1)) (Fin n))
      (fun W => ∃ S, S.card < M ∧ HasUnequalMagnitudeRelation (headRows S W)) ≤
        (M : ℝ) * (n : ℝ) ^ M * ((2 : ℝ) ^ 256 * ((51 : ℝ) / 200) ^ n) := by
  have hp0' : 0 ≤ p := by linarith
  have hp1' : p ≤ 1 := by linarith
  have hpoint (S : Finset (Fin (n - 1))) (hS : S.card < M) :
      prob (bernMat p (Fin (n - 1)) (Fin n))
        (fun W => HasUnequalMagnitudeRelation (headRows S W)) ≤
          (2 : ℝ) ^ 256 * ((51 : ℝ) / 200) ^ n := by
    have he := prob_bernMat_row_embedding (κ := Fin n) p
      (S.orderEmbOfFin rfl).toEmbedding
      (HasUnequalMagnitudeRelation (n := n))
    exact he.le.trans (prob_unequal_relation_le hp0 hp1 S.card n (by omega))
  have h := prob_smallSubsets_exists_le hp0' hp1' (by positivity :
      (0 : ℝ) ≤ (2 : ℝ) ^ 256 * ((51 : ℝ) / 200) ^ n)
    (fun S W => HasUnequalMagnitudeRelation (headRows S W)) hpoint
  have he : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
  rwa [he] at h

theorem prob_six_circuit_le {p : ℝ} (hp0 : (499 : ℝ) / 1000 ≤ p)
    (hp1 : p ≤ (501 : ℝ) / 1000) (n : ℕ) :
    prob (bernMat p (Fin (n - 1)) (Fin n)) (HasBalancedCircuit 6) ≤
      64 * (n : ℝ) ^ 6 * ((317 : ℝ) / 1000) ^ n := by
  have h := prob_hasBalancedCircuit_le (by linarith) (by linarith) hp1 (by linarith)
    (m := n - 1) (n := n) (by norm_num : 0 < 6)
  norm_num [Nat.choose] at h
  have hcount : ((n - 1 : ℕ) : ℝ) ^ 6 ≤ (n : ℝ) ^ 6 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n 1)) 6
  have hbase : (20 * ((501 : ℝ) / 1000) ^ 6) ^ n ≤ ((317 : ℝ) / 1000) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left hcount (by norm_num : (0 : ℝ) ≤ 64)) hbase
    (by positivity) (by positivity)
  exact h.trans (by nlinarith only [ht])

theorem prob_eight_circuit_le {p : ℝ} (hp0 : (499 : ℝ) / 1000 ≤ p)
    (hp1 : p ≤ (501 : ℝ) / 1000) (n : ℕ) :
    prob (bernMat p (Fin (n - 1)) (Fin n)) (HasBalancedCircuit 8) ≤
      256 * (n : ℝ) ^ 8 * ((139 : ℝ) / 500) ^ n := by
  have h := prob_hasBalancedCircuit_le (by linarith) (by linarith) hp1 (by linarith)
    (m := n - 1) (n := n) (by norm_num : 0 < 8)
  norm_num [Nat.choose] at h
  have hcount : ((n - 1 : ℕ) : ℝ) ^ 8 ≤ (n : ℝ) ^ 8 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n 1)) 8
  have hbase : (70 * ((501 : ℝ) / 1000) ^ 8) ^ n ≤ ((139 : ℝ) / 500) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left hcount (by norm_num : (0 : ℝ) ≤ 256)) hbase
    (by positivity) (by positivity)
  exact h.trans (by nlinarith only [ht])

end
end NearFair.RefinedCompressible
