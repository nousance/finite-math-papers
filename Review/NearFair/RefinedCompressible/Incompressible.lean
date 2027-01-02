module
public import Review.NearFair.Analytic.TwoSpare
@[expose] public section
namespace NearFair.RefinedCompressible
open Tikhomirov Matrix Finset FiniteMath.NearFair.Analytic
noncomputable section

theorem two_spare_columns_twenty_seven {δ ν : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ m : ℕ, n₀ ≤ m + 1 → ∀ p : ℝ, |p - 1 / 2| ≤ w →
        prob (bernMat p (Fin (m + 1)) (Fin (m + 2))) (HasIncompressibleLeftKernel δ ν) ≤
          (27 / 100 : ℝ) ^ (m + 1) := by
  obtain ⟨w, L, hw, hwcap, hL, hB⟩ := two_spare_columns
    hδ hδ1 hν hν1 (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨n₁, hn₁, hB⟩ := hB (1 / 100) (by norm_num)
  obtain ⟨n₂, hP⟩ := Tikhomirov.TheoremA.exists_poly_mul_pow_le
    (a := 2601 / 10000) (b := 27 / 100) (by norm_num) (by norm_num) (1 + L ^ 2)
  refine ⟨w, hw, hwcap, n₁ + n₂, by omega, ?_⟩
  intro m hm p hp
  have h := hB m (by omega) p hp
  have hbase : (1 / 100 : ℝ) ^ (m + 1) ≤ (2601 / 10000 : ℝ) ^ (m + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hpow : (L * ((1 / 2 : ℝ) + 1 / 100) ^ (m + 1)) ^ 2 =
      L ^ 2 * (2601 / 10000 : ℝ) ^ (m + 1) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm (m + 1) 2, pow_mul]
    norm_num
  rw [hpow] at h
  have hterm : (1 / 100 : ℝ) ^ (m + 1) + L ^ 2 * (2601 / 10000 : ℝ) ^ (m + 1) ≤
      (1 + L ^ 2) * (2601 / 10000 : ℝ) ^ (m + 1) := by nlinarith only [hbase]
  have hdim : ((m : ℝ) + 2) * ((m : ℝ) + 1) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  have hb0 : 0 ≤ (1 + L ^ 2) * (2601 / 10000 : ℝ) ^ (m + 1) := by positivity
  calc _ ≤ ((m : ℝ) + 2) * ((m : ℝ) + 1) *
      ((1 + L ^ 2) * (2601 / 10000 : ℝ) ^ (m + 1)) :=
        h.trans (mul_le_mul_of_nonneg_left hterm (by positivity))
    _ ≤ ((((m + 1 : ℕ) : ℝ) + 1) ^ 2) *
        ((1 + L ^ 2) * (2601 / 10000 : ℝ) ^ (m + 1)) := mul_le_mul_of_nonneg_right hdim hb0
    _ = (1 + L ^ 2) * ((((m + 1 : ℕ) : ℝ) + 1) ^ 2) *
        (2601 / 10000 : ℝ) ^ (m + 1) := by ring
    _ ≤ _ := hP (m + 1) (by omega)

end
end NearFair.RefinedCompressible
