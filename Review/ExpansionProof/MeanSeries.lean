module

public import Review.ExpansionProof.Model

@[expose] public section

/-! # Uniform cost for the frequencies and sum of reciprocal orders -/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

namespace Mean

open Filter

variable {m q : ℕ} {c₂ c₃ lam ε δ : ℝ}

/-- A finite threshold sufficient for the estimate. The last two inequalities
pay for the Fourier error and the sum of reciprocal orders respectively. -/
def LargeEnough (c₂ ε : ℝ) (m : ℕ) : Prop :=
  1 ≤ (m : ℝ) ∧ 8 / ε ≤ c₂ * m ∧ 2 * (1 + c₂) ≤ (ε / 4) ^ 2 * m

theorem eventually_largeEnough (hc : 0 < c₂) (hε : 0 < ε) :
    ∀ᶠ m in atTop, LargeEnough c₂ ε m := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_ge_atTop (8 / ε / c₂)),
    h.eventually (eventually_ge_atTop (2 * (1 + c₂) / (ε / 4) ^ 2))] with m h₁ h₂ h₃
  refine ⟨h₁, ?_, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hc).mp h₂
  · rw [mul_comm ((ε / 4) ^ 2)]
    exact (div_le_iff₀ (by positivity : 0 < (ε / 4) ^ 2)).mp h₃

/-- Absorb the frequency cost uniformly over every retained order and bias. -/
theorem uniform_frequency (hc : c₂ ≤ c₃ / 8) (hε : 0 < ε) (hm : LargeEnough c₂ ε m)
    (hd : |δ| ≤ ε / 16) (hq : (q : ℝ) ≤ Real.exp (c₂ * m)) :
    Real.exp (lam * m * Real.log 2 + ((m : ℝ) + 1) *
      (2 * |δ| + (q : ℝ) * Real.exp (-(c₃ / 4 * m)))) ≤
      Real.exp ((lam * Real.log 2 + ε / 2) * m) := by
  have hdecay : (q : ℝ) * Real.exp (-(c₃ / 4 * m)) ≤ Real.exp (-(c₂ * m)) := by
    refine (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) m)]
  have hsmall : Real.exp (-(c₂ * m)) ≤ ε / 8 := by
    have h : 8 / ε ≤ Real.exp (c₂ * m) := hm.2.1.trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    rw [Real.exp_neg]
    simpa only [inv_div] using inv_anti₀ (by positivity : 0 < 8 / ε) h
  have hboth : 2 * |δ| + (q : ℝ) * Real.exp (-(c₃ / 4 * m)) ≤ ε / 4 := by
    linarith only [hd, hdecay.trans hsmall]
  have hbound : ((m : ℝ) + 1) * (2 * |δ| + (q : ℝ) * Real.exp (-(c₃ / 4 * m))) ≤
      (2 * (m : ℝ)) * (ε / 4) :=
    mul_le_mul (by linarith only [hm.1]) hboth (by positivity) (by positivity)
  apply Real.exp_le_exp.mpr
  linarith only [hbound]

private theorem harmonic (n : ℕ) :
    (∑ q ∈ Icc 1 n, 2 / (q : ℝ)) ≤ 2 * (1 + Real.log n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos _)]
    by_cases hn : n = 0
    · subst n
      norm_num
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hp' : (0 : ℝ) < ↑(n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hp' hp)
    rw [Real.log_div hp'.ne' hp.ne', inv_div] at h
    have he : 1 - (n : ℝ) / (↑(n + 1 : ℕ)) = 1 / (↑(n + 1 : ℕ) : ℝ) := by
      conv_lhs => lhs; rw [← div_self hp'.ne']
      rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    rw [he] at h
    rw [← mul_one_div (2 : ℝ) (↑(n + 1 : ℕ))]
    linarith only [ih, h]

theorem harmonic_exp (hc : 0 < c₂) (m : ℕ) :
    (∑ q ∈ Icc 1 ⌊Real.exp (c₂ * m)⌋₊, 2 / (q : ℝ)) ≤ 2 * (1 + c₂ * m) := by
  have hp := Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg hc.le (Nat.cast_nonneg m)))
  have h := Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.floor_le (Real.exp_pos _).le)
  rw [Real.log_exp] at h
  exact (harmonic _).trans (by linarith only [h])

theorem sum_cost (hc : 0 < c₂) (hε : 0 < ε) (hm : LargeEnough c₂ ε m) :
    (∑ q ∈ Icc 1 ⌊Real.exp (c₂ * m)⌋₊, 2 / (q : ℝ)) *
      Real.exp ((lam * Real.log 2 + ε / 2) * m) ≤
      Real.exp ((lam * Real.log 2 + ε) * m) := by
  have hpoly : 2 * (1 + c₂ * m) ≤ Real.exp (ε / 2 * m) := by
    calc
      _ ≤ 2 * (1 + c₂) * m := by linarith only [hm.1]
      _ ≤ ((ε / 4) ^ 2 * m) * m :=
        mul_le_mul_of_nonneg_right hm.2.2 (Nat.cast_nonneg _)
      _ = (ε / 4 * m) ^ 2 := by ring
      _ ≤ Real.exp (ε / 4 * m) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
      _ = _ := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
  refine (mul_le_mul_of_nonneg_right ((harmonic_exp hc m).trans hpoly)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end Mean

end FiniteMath.Boundary
end
