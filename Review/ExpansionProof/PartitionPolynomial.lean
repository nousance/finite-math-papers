module

public import Review.ExpansionProof.PartitionPairs
public import Mathlib.Analysis.SpecialFunctions.Choose

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Partition

open Finset Filter Topology Asymptotics
open scoped Classical

variable {k s : ℕ}

/-! # Leading term and degree bound for the signed copy corrections -/

theorem lower_choose (hk : k < s) :
    Tendsto (fun m : ℕ => (m.choose k : ℝ) / (m : ℝ)^s) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_
    (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ))
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hc : (m.choose k : ℝ) ≤ (m : ℝ)^(s-1) :=
    (show (m.choose k : ℝ) ≤ (m : ℝ)^k by exact_mod_cast Nat.choose_le_pow m k).trans
      (pow_le_pow_right₀ hm' (by omega))
  rw [div_le_div_iff₀ (by positivity) hm0, one_mul,
    show (m : ℝ)^s = m^(s-1) * m by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  exact mul_le_mul_of_nonneg_right hc hm0.le

theorem leading_choose (s : ℕ) :
    Tendsto (fun m : ℕ => (m.choose s : ℝ) / (m : ℝ)^s)
      atTop (𝓝 (1 / (s.factorial : ℝ))) := by
  have h := (isEquivalent_choose s).div (IsEquivalent.refl (u := fun m : ℕ => (m : ℝ)^s))
  refine h.tendsto_nhds_iff.mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [Pi.div_apply]
  field_simp

theorem lower_sum (hk : k ≤ s) (f : ℕ → ℕ) :
    Tendsto (fun m : ℕ => ((∑ i ∈ range k, m.choose i * f i : ℕ) : ℝ) / (m : ℝ)^s)
      atTop (𝓝 0) := by
  have ht (i) (hi : i ∈ range k) :
      Tendsto (fun m : ℕ => (m.choose i : ℝ) * f i / (m : ℝ)^s) atTop (𝓝 0) := by
    have hl := (lower_choose ((mem_range.mp hi).trans_le hk)).mul_const (f i : ℝ)
    simpa only [zero_mul, div_mul_eq_mul_div] using hl
  have hh := tendsto_finsetSum (f := fun i (m : ℕ) => (m.choose i : ℝ) * f i / (m : ℝ)^s)
    (a := fun _ => (0 : ℝ)) (range k) ht
  simpa only [Nat.cast_sum, Nat.cast_mul, sum_div, sum_const_zero] using hh

/-- Matchings contribute the leading constant at every copy defect,
including the empty matching when t = 0. -/
theorem A_limit (t : ℕ) :
    Tendsto (fun m : ℕ => (A t m : ℝ) / (m : ℝ)^(2*t))
      atTop (𝓝 (1 / (t.factorial : ℝ))) := by
  have hl := lower_sum (le_refl (2*t)) (aCoeff t)
  have he := hl.add ((leading_choose (2*t)).mul_const (aCoeff t (2*t) : ℝ))
  have hc : (t.factorial : ℝ) * (aCoeff t (2*t) : ℝ) = (2*t).factorial :=
    by exact_mod_cast aCoeff_top t
  have htop : (1 / ((2*t).factorial : ℝ)) * (aCoeff t (2*t) : ℝ) = 1 / t.factorial := by
    field_simp
    linarith
  rw [zero_add, htop] at he
  refine he.congr' (.of_forall fun m => ?_)
  simp only [A_choose, sum_range_succ, Nat.cast_add, Nat.cast_mul, add_div, div_mul_eq_mul_div]

theorem I_limit {d s : ℕ} (hs : 2*(d+1) < s) :
    Tendsto (fun m : ℕ => (I d m : ℝ) / (m : ℝ)^s) atTop (𝓝 0) := by
  have ht := lower_sum (Nat.succ_le_of_lt hs) (iCoeff d)
  simpa only [I_choose] using ht

end FiniteMath.Boundary.Expansion.Partition
end
