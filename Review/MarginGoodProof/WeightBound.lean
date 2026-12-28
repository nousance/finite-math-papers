module

public import Review.MarginGoodProof.Witness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # Few rows carry all short relations in the first range -/

noncomputable section
namespace MarginGood

lemma weight_small {m k : ℕ} (hm : 2 ^ 14 < m) (hk : 1 ≤ k) (h : (k : ℝ) ≤ Real.log m) :
    (k + 1) * ⌊(k : ℝ) * ((m : ℝ) / k) ^ (1 / 4 : ℝ)⌋₊ < m := by
  have mr : (2 : ℝ) ^ 14 < m := by exact_mod_cast hm
  have m0 : (0 : ℝ) < m := by linarith [show (0 : ℝ) < 2 ^ 14 by norm_num]
  have kr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set q : ℝ := (m : ℝ) ^ (1 / 8 : ℝ) with hq
  have q0 : 0 < q := Real.rpow_pos_of_pos m0 _
  have q8 : q ^ 8 = m := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul m0.le]; norm_num
  have q2 : (m : ℝ) ^ (1 / 4 : ℝ) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul m0.le]; norm_num
  have kq : (k : ℝ) ≤ 8 * q := by
    have := Real.log_le_rpow_div m0.le (show (0 : ℝ) < 1 / 8 by norm_num)
    rw [← hq] at this
    linarith
  have big : 128 < q ^ 4 := by
    have : (128 : ℝ) ^ 2 < (q ^ 4) ^ 2 := by rw [← pow_mul, q8]; norm_num at mr ⊢; exact mr
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  have fl : (⌊(k : ℝ) * ((m : ℝ) / k) ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ k * q ^ 2 := by
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [← q2]
    gcongr
    exact div_le_self m0.le kr
  have : ((k + 1 : ℕ) : ℝ) * (⌊(k : ℝ) * ((m : ℝ) / k) ^ (1 / 4 : ℝ)⌋₊ : ℝ) < m := by
    push_cast
    calc _ ≤ (2 * k : ℝ) * (k * q ^ 2) := by gcongr; linarith
      _ ≤ (2 * (8 * q)) * ((8 * q) * q ^ 2) := by gcongr
      _ = 128 * q ^ 4 := by ring
      _ < q ^ 4 * q ^ 4 := by gcongr
      _ = m := by rw [← q8]; ring
  exact_mod_cast this

end MarginGood
