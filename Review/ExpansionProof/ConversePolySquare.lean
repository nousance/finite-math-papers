module

public import Review.ExpansionProof.ConverseRow
public import Review.ExpansionProof.PolyStripsRates

@[expose] public section

/-! # Pair-free singularity at every polynomial order -/

noncomputable section
namespace FiniteMath.Boundary.Converse

open Filter PolyStrips

theorem Rapid.mul_index {B : ℝ} {f : ℕ → ℝ} (h : Rapid B f) :
    Rapid B (fun n => (n:ℝ) * f n) := by
  intro k
  filter_upwards [h (k+1)] with n hn
  rwa [pow_succ, mul_assoc] at hn

/-- The polynomial factor in a single fresh test is absorbed by the
arbitrary inverse power in the random-span input. -/
theorem extra_times_threshold (hX : XieSpan) {L : ℝ} (hL : 0 < L) (D : ℕ) :
    Rapid (1/2) (fun n => extraProb n * threshold L D n) := by
  rw [← mul_one (1/2:ℝ)]
  refine scale (rapid_extra hX) extraProb_nonneg (by norm_num) (L * 2^D) D ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n:ℝ)+1 ≤ 2*n := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hE := extraProb_nonneg n
  calc
    _ ≤ extraProb n * (L * (2*(n:ℝ))^D * (1/2)^n) := by
      unfold threshold
      gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The square estimate uses only the bounded-gap, zero-target
specialization of the atom bound, together with the random-span input. -/
theorem rapid_square (hA : PolyAtoms) (hX : XieSpan) :
    Rapid (1/2) (fun n => sigma n 0 0) := by
  obtain ⟨α, ν, w, c, hα, _, hν, _, hw, hc, hc', hcomp⟩ := Square.compression_gap 0 le_rfl
  let β := min α (1/4)
  let μ := min ν (1/2)
  obtain ⟨L, D, hL, hpoly⟩ := hA β μ (lt_min hα (by norm_num)) (min_le_right _ _)
    (lt_min hν (by norm_num)) (min_le_right _ _)
  let C (n : ℕ) := prob 0 (1/2) (1/2) (Square.leftCompressed (n := n) α ν)
  let E (n : ℕ) := prob 0 (1/2) (1/2)
    (polyBad (m := n) (l := n-1) β μ (threshold L D n) ⊥)
  have hC : Below (1/2) C := by
    refine ⟨c, hc, hc', hcomp.mono fun n hn => ?_⟩
    simpa only [C, pos, neg, sub_zero, add_zero, one_mul] using hn 0 0 le_rfl hw.le (by simp)
  have hE : Below (1/2) E := by
    refine ⟨1/4, by norm_num, by norm_num, ?_⟩
    filter_upwards [hpoly 1 0 (1/4) (by norm_num)] with n hn
    exact hn (n-1) (by omega) ⊥ (by simp)
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  have hmain := hC.rapid.add
    ((hE.rapid.add (extra_times_threshold hX hL D) hp).mul_index) hp
  refine hmain.mono ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain _ | m := n
  · omega
  exact sigma_row_bound (threshold_nonneg hL D (m+1)) α ν m

end FiniteMath.Boundary.Converse
end
