module

public import Review.NearFair.Analytic.RectangularExtensionNumeric
public import Review.NearFair.RectangularScales
public import Review.NearFair.General.UniformRates

@[expose] public section

/-! # Rectangular circuit remainders with a fixed number of rows removed

Randomly extending the rows preserves dependence. Conditional on the old
matrix, each new short relation fixes the added row. Its probability is at most
the full row atom. This gives a multiplicative extension bound, so a fixed
number of extensions preserves the exponential base.
-/

namespace FiniteMath.NearFair.Analytic

open Tikhomirov Matrix Finset
open _root_.NearFair _root_.NearFair.General
open scoped Classical

noncomputable section

theorem uniformExp_rectangular_missing {K : Finset ℕ} {b : ℝ}
    (hK : K ⊆ {4, 6}) (hR : RectangularCircuitBound K b)
    (a : ℕ) (ha : 1 ≤ a) :
    UniformExp (fun n p => prob (bernMat p (Fin (n - a)) (Fin n))
      (RankDefectWith 1 (NoShortRows K))) b := by
  obtain ⟨w, C, hw, hwcap, hC, hR⟩ := hR
  obtain ⟨N, hN1, hstep⟩ := exists_row_extension_le_two
  refine ⟨w, (2 : ℝ) ^ a * C, hw, hwcap, by positivity, N + a, ?_⟩
  intro n hn p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.mp hp).2]
  have hpquarter : |p - 1 / 2| ≤ 1 / 4 := hp.trans (by linarith)
  let P : ℕ → ℝ := fun m => prob (bernMat p (Fin m) (Fin n))
    (RankDefectWith 1 (NoShortRows K))
  have hst : ∀ m : ℕ, m + 1 ≤ n → P m ≤ 2 * P (m + 1) := by
    intro m hm
    exact hstep n (by omega) m hm K hK p hpquarter
  have hd : n - a + (a - 1) = n - 1 := by omega
  have hiter := row_extension_iterate hst (n - a) (a - 1) (by omega)
  rw [hd] at hiter
  have hpow : (2 : ℝ) ^ (a - 1) ≤ (2 : ℝ) ^ a :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hP : 0 ≤ P (n - 1) :=
    (isLaw_bernMat hp0 hp1 (Fin (n - 1)) (Fin n)).prob_nonneg _
  calc P (n - a) ≤ (2 : ℝ) ^ (a - 1) * P (n - 1) := hiter
    _ ≤ (2 : ℝ) ^ a * P (n - 1) := mul_le_mul_of_nonneg_right hpow hP
    _ ≤ (2 : ℝ) ^ a * (C * b ^ n) :=
      mul_le_mul_of_nonneg_left (hR n p hp) (by positivity)
    _ = ((2 : ℝ) ^ a * C) * b ^ n := by ring

theorem uniformExp_rectangular_second_missing (a : ℕ) (ha : 1 ≤ a) :
    UniformExp (fun n p => prob (bernMat p (Fin (n - a)) (Fin n))
      (RankDefectWith 1 (NoShortRows {4}))) ((17 : ℝ) / 50) := by
  exact uniformExp_rectangular_missing (by simp) rectangular_second_bound a ha

theorem uniformExp_rectangular_third_missing (a : ℕ) (ha : 1 ≤ a) :
    UniformExp (fun n p => prob (bernMat p (Fin (n - a)) (Fin n))
      (RankDefectWith 1 (NoShortRows {4, 6}))) ((7 : ℝ) / 25) := by
  exact uniformExp_rectangular_missing (by rfl) rectangular_third_bound a ha

#print axioms uniformExp_rectangular_second_missing
#print axioms uniformExp_rectangular_third_missing

end

end FiniteMath.NearFair.Analytic
