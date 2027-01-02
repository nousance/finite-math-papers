module
public import Review.NearFair.General.UniformRates
@[expose] public section
namespace NearFair.General
open Finset Tikhomirov Filter Topology
noncomputable section

theorem strictRate_of_le {F G : ℕ → ℝ → ℝ} {s w : ℝ} {N : ℕ}
    (hw : 0 < w) (hFG : ∀ n, N ≤ n → ∀ p, |p - 1 / 2| ≤ w → F n p ≤ G n p)
    (hG : StrictRate G s) : StrictRate F s := by
  obtain ⟨a, ha, has, hG⟩ := hG
  exact ⟨a, ha, has, uniformExp_of_le hw hFG hG⟩

theorem strictRate_zero {s : ℝ} (hs : 0 < s) : StrictRate (fun (_ : ℕ) (_ : ℝ) => 0) s := by
  refine ⟨s / 2, by positivity, by linarith, ?_⟩
  exact ⟨1 / 200, 1, by norm_num, le_rfl, by norm_num, 0, fun n _ p _ => by positivity⟩

theorem strictRate_finset_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (F : ι → ℕ → ℝ → ℝ) {s : ℝ} (hs : 0 < s)
    (hF : ∀ i ∈ S, StrictRate (F i) s) :
    StrictRate (fun n p => ∑ i ∈ S, F i n p) s := by
  induction S using Finset.induction_on with
  | empty => simpa using strictRate_zero hs
  | @insert i S hi ih =>
      have hiF := hF i (mem_insert_self _ _)
      have hSF := ih (fun j hj => hF j (mem_insert_of_mem hj))
      simpa only [sum_insert hi] using strictRate_add hiF hSF

theorem exists_bias_power_lt (d : ℕ) {b : ℝ} (hb : (1 / 2 : ℝ) ^ d < b) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 200 ∧ (1 / 2 + w) ^ d < b := by
  have hc : ContinuousAt (fun x : ℝ => (1 / 2 + x) ^ d) 0 := by fun_prop
  have ht : ∀ᶠ x : ℝ in 𝓝 0, (1 / 2 + x) ^ d < b :=
    hc.eventually (gt_mem_nhds (by simpa only [add_zero] using hb))
  obtain ⟨ε, hε, hεprop⟩ := Metric.eventually_nhds_iff.mp ht
  let w := min (ε / 2) (1 / 200)
  have hw : 0 < w := lt_min (by positivity) (by norm_num)
  have hwε : w < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨w, hw, min_le_right _ _, ?_⟩
  exact hεprop (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hw] using hwε)

theorem uniformExp_bias_power (d : ℕ) {b : ℝ} (hb : (1 / 2 : ℝ) ^ d < b) :
    UniformExp (fun n p => (max p (1 - p)) ^ (d * n)) b := by
  obtain ⟨w, hw, hwcap, hpow⟩ := exists_bias_power_lt d hb
  refine ⟨w, 1, hw, hwcap, by norm_num, 0, ?_⟩
  intro n _ p hp
  have hp0 : 0 ≤ p := by linarith [(abs_le.mp hp).1]
  have hmax0 : 0 ≤ max p (1 - p) := hp0.trans (le_max_left _ _)
  have hmax : max p (1 - p) ≤ 1 / 2 + w :=
    max_le (by linarith [(abs_le.mp hp).2]) (by linarith [(abs_le.mp hp).1])
  change (max p (1 - p)) ^ (d * n) ≤ 1 * b ^ n
  rw [pow_mul, one_mul]
  exact pow_le_pow_left₀ (pow_nonneg hmax0 d)
    ((pow_le_pow_left₀ hmax0 hmax d).trans hpow.le) n

theorem strictRate_bias_power (d : ℕ) {b : ℝ} (hb : (1 / 2 : ℝ) ^ d < b) :
    StrictRate (fun n p => (max p (1 - p)) ^ (d * n)) b := by
  obtain ⟨a, ha, hab⟩ := exists_between hb
  exact ⟨a, (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) d).trans ha,
    hab, uniformExp_bias_power d ha⟩

theorem half_le_max_bias (p : ℝ) : (1 / 2 : ℝ) ≤ max p (1 - p) := by
  have h₁ := le_max_left p (1 - p)
  have h₂ := le_max_right p (1 - p)
  linarith

theorem bias_pow_sub_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s t : ℕ) :
    (max p (1 - p)) ^ (s - t) ≤ (2 : ℝ) ^ t * (max p (1 - p)) ^ s := by
  have hh : 0 < max p (1 - p) := lt_of_lt_of_le (by norm_num) (half_le_max_bias p)
  have hh1 : max p (1 - p) ≤ 1 := max_le hp1 (by linarith)
  have h := pow_missing_rows_le hh hh1 (Nat.sub_le s t) (by omega : s - (s - t) ≤ t)
  have hi : ((max p (1 - p)) ^ t)⁻¹ ≤ (2 : ℝ) ^ t := by
    have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (half_le_max_bias p) t
    have ht' := inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) t) ht
    simpa only [inv_pow, one_div, inv_inv] using ht'
  exact h.trans (mul_le_mul_of_nonneg_right hi (pow_nonneg hh.le s))

end
end NearFair.General
