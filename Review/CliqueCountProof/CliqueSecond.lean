module

public import Review.CliqueCountProof.CliquePrecision

@[expose] public section
/-!
# The second term in all three logarithmic deficits
-/
noncomputable section
namespace CliqueCounts
open Finset
open scoped Classical

open Real Filter Build Window
open scoped Topology

def secondDeficit (n : ℕ) (x : ℝ) : ℝ :=
  let L := logSize n
  let U := logLog n
  ((n-x) - L^2/(2*U))*U^2/(L^2*logb 2 U)

theorem second_order : ∀ᶠ n : ℕ in atTop,
    Expansion n (logb 2 #(spectrum n)) ∧ Expansion n (width n) ∧
    Expansion n (logb 2 (endpoint n)) := by
  have h1 := precision (fun n => logb 2 #(spectrum n)) (by
    filter_upwards [wide] with n hw
    have hl : n ≤ width n + budget n + 1 := by omega
    have hl' : (n:ℝ) ≤ width n + (budget n:ℝ) + 1 := by exact_mod_cast hl
    exact ⟨by linarith [width_le_log n],by linarith⟩)
  have h2 := precision (fun n => (width n:ℝ)) (by
    filter_upwards [wide] with n hw
    have hl : n ≤ width n + budget n + 1 := by omega
    have hl' : (n:ℝ) ≤ width n + (budget n:ℝ) + 1 := by exact_mod_cast hl
    exact ⟨by linarith,by linarith [width_le_log n]⟩)
  have h3 := precision (fun n => logb 2 (endpoint n)) (by
    filter_upwards [endpoint_window] with n he
    exact ⟨by linarith [he.1],he.2⟩)
  exact h1.and (h2.and h3)

private lemma limit_second (x : ℕ → ℝ) (h : ∀ᶠ n in atTop, Expansion n (x n)) :
    Tendsto (fun n => secondDeficit n (x n)) atTop (𝓝 (1/2)) := by
  have ht : Tendsto (fun n => logb 2 (logLog n)) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp logLog_top
  have err := ht.const_div_atTop 1024
  have a := (tendsto_const_nhds (x := (1:ℝ)/2)).sub err
  have b := (tendsto_const_nhds (x := (1:ℝ)/2)).add err
  rw [sub_zero] at a
  rw [add_zero] at b
  have hb : ∀ᶠ n in atTop,
      1/2 - 1024/logb 2 (logLog n) ≤ secondDeficit n (x n) ∧
      secondDeficit n (x n) ≤ 1/2 + 1024/logb 2 (logLog n) := by
    filter_upwards [h,ht.eventually (eventually_gt_atTop 0),
      logSize_top.eventually (eventually_gt_atTop 0),
      logLog_top.eventually (eventually_gt_atTop 0)] with n he hv hl hu
    obtain ⟨a,b⟩ := abs_le.mp he.2
    unfold secondDeficit
    dsimp
    field_simp at a b ⊢
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' a b (hb.mono fun _ u => u.1)
    (hb.mono fun _ u => u.2)

theorem spectrum_second :
    Tendsto (fun n => secondDeficit n (logb 2 #(spectrum n))) atTop (𝓝 (1/2)) :=
  limit_second _ (second_order.mono fun _ h => h.1)

theorem residue_second :
    Tendsto (fun n => secondDeficit n (width n)) atTop (𝓝 (1/2)) :=
  limit_second _ (second_order.mono fun _ h => h.2.1)

theorem interval_second :
    Tendsto (fun n => secondDeficit n (logb 2 (endpoint n))) atTop (𝓝 (1/2)) :=
  limit_second _ (second_order.mono fun _ h => h.2.2)

end CliqueCounts
