module

public import Review.DiagonalWideRareProof.Tails
public import Review.DiagonalChiSquare.Solution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # The limit law on an interval -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalRare
open Finset MeasureTheory Filter Topology
open DiagonalWide (chi gau_mass gau_int gau)
open FiniteMath.Verification
open scoped Classical

variable {k : ℕ}

theorem no_atom (hk : 0 < k) (t : ℝ) : volume {g : Fin k → ℝ | ∑ i, g i ^ 2 = t} = 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hm : MeasurableSet {g : Fin k → ℝ | ∑ i, g i ^ 2 = t} := sq_meas (measurableSet_singleton t)
  rw [← (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage hm.nullMeasurableSet]
  refine measure_mono_null (fun g hg => ?_) (Measure.addHaar_sphere (volume : Measure (EuclideanSpace ℝ (Fin k))) 0 √t)
  have hg : ∑ i, g i ^ 2 = t := hg
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, ← hg]
  congr 1; exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

/-- Trapezoids close to the indicator of [a, b]. -/
def trap (a b c : ℝ) (j : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (c + j * min (t - a) (b - t)))

theorem trap_cont (a b c : ℝ) (j : ℕ) : Continuous (trap a b c j) := by unfold trap; fun_prop

theorem trap_abs (a b c : ℝ) (j : ℕ) (t : ℝ) : |trap a b c j t| ≤ 1 := by
  unfold trap; rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (by norm_num) (min_le_left _ _)

theorem trap_zero (a b : ℝ) (j : ℕ) (t : ℝ) : trap a b 0 j t ≤ ind (Set.Icc a b) t := by
  unfold ind; split_ifs with h
  · exact (abs_le.1 (trap_abs _ _ _ _ _)).2
  · refine max_le le_rfl ((min_le_right _ _).trans ?_)
    have : min (t - a) (b - t) ≤ 0 := by
      by_contra hc; push Not at hc
      exact h ⟨by linarith [(lt_min_iff.1 hc).1], by linarith [(lt_min_iff.1 hc).2]⟩
    rw [zero_add]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) this

theorem trap_one (a b : ℝ) (j : ℕ) (t : ℝ) : ind (Set.Icc a b) t ≤ trap a b 1 j t := by
  unfold ind; split_ifs with h
  · refine le_max_of_le_right (le_min le_rfl ?_)
    have : 0 ≤ min (t - a) (b - t) := le_min (by linarith [h.1]) (by linarith [h.2])
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) this
    linarith
  · exact le_max_left _ _

theorem trap_lim (a b c t : ℝ) (h : min (t - a) (b - t) ≠ 0) : Tendsto (fun j => trap a b c j t) atTop (𝓝 (ind (Set.Icc a b) t)) := by
  rcases h.lt_or_gt with h | h
  · have e : ind (Set.Icc a b) t = 0 := if_neg fun hc => absurd (le_min (by linarith [hc.1] : 0 ≤ t - a) (by linarith [hc.2] : 0 ≤ b - t)) (not_le.2 h)
    rw [e]
    have l : Tendsto (fun j : ℕ => c + (j : ℝ) * min (t - a) (b - t)) atTop atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg h)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l.eventually_le_atBot 0] with j hj
    exact (max_eq_left ((min_le_right _ _).trans hj)).symm
  · have e : ind (Set.Icc a b) t = 1 := if_pos ⟨by linarith [(lt_min_iff.1 h).1], by linarith [(lt_min_iff.1 h).2]⟩
    rw [e]
    have l : Tendsto (fun j : ℕ => c + (j : ℝ) * min (t - a) (b - t)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const h)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [l.eventually_ge_atTop 1] with j hj
    unfold trap; rw [min_eq_left hj]; norm_num

theorem chi_trap (hk : 0 < k) (a b c D : ℝ) :
    Tendsto (fun j => chi k fun t => trap a b c j (t - D)) atTop (𝓝 (chi k fun t => ind (Set.Icc a b) (t - D))) := by
  unfold chi
  refine Tendsto.const_mul _ ?_
  have i := intg (k := k) (b := 1 / 2) (by norm_num) (ψ := fun _ => 1) measurable_const (M := 1) (by simp)
  refine tendsto_integral_of_dominated_convergence _ (fun j => ?_) i (fun j => Eventually.of_forall fun g => ?_) ?_
  · exact (intg (k := k) (b := 1 / 2) (by norm_num) (ψ := fun t => trap a b c j (t - D)) ((trap_cont a b c j).measurable.comp (measurable_id.sub_const D))
      (M := 1) fun t => trap_abs _ _ _ _ _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (trap_abs _ _ _ _ _) (Real.exp_pos _).le
  · have z1 := no_atom hk (D + a)
    have z2 := no_atom hk (D + b)
    have a1 : ∀ᵐ g : Fin k → ℝ, ∑ i, g i ^ 2 ≠ D + a := compl_mem_ae_iff.2 z1
    have a2 : ∀ᵐ g : Fin k → ℝ, ∑ i, g i ^ 2 ≠ D + b := compl_mem_ae_iff.2 z2
    filter_upwards [a1, a2] with g h1 h2
    refine Tendsto.const_mul _ (trap_lim a b c _ fun hc => ?_)
    rcases min_choice (∑ i, g i ^ 2 - D - a) (b - (∑ i, g i ^ 2 - D)) with h | h
    · rw [h] at hc; exact h1 (by linarith)
    · rw [h] at hc; exact h2 (by linarith)

theorem mean_mono {m n d e : ℕ} {X X' : (Fin m → Fin n → Bool) → ℝ} (h : ∀ H, X H ≤ X' H) :
    DiagonalChiSquare.mean m n d e (fun _ => True) X ≤ DiagonalChiSquare.mean m n d e (fun _ => True) X' :=
  div_le_div_of_nonneg_right (sum_le_sum fun H _ => h H) (Nat.cast_nonneg _)

/-- The statistic of display (chisq). -/
def st (m n d : ℕ) (H : Fin m → Fin n → Bool) : ℝ := 8 * (DiagonalChiSquare.Y d H - DiagonalChiSquare.Y₀ m n d) / (DiagonalChiSquare.γ m * ((n : ℕ) : ℝ))

/-- The probability that the statistic lies in [a, b] converges to the probability under the limit law. -/
theorem interval {m : ℕ} (hm : Even m) (h4 : 4 ≤ m) (a b : ℝ) :
    Tendsto (fun k : ℕ => DiagonalChiSquare.mean m (m.choose (m / 2) * k) (m.choose (m / 2) * k / 2) (m / 2) (fun _ => True)
      fun H => ind (Set.Icc a b) (st m (m.choose (m / 2) * k) (m.choose (m / 2) * k / 2) H)) atTop
      (𝓝 (chi (m * (m - 3) / 2) fun t => ind (Set.Icc a b) (t - m * (m - 3) / 2))) := by
  have hk : 0 < m * (m - 3) / 2 := by
    have : 4 * 1 ≤ m * (m - 3) := Nat.mul_le_mul h4 (by omega)
    omega
  have L : ∀ c j, _ := fun c j => DiagonalChiSquare.limit_law hm h4 (trap_cont a b c j) ⟨1, trap_abs a b c j⟩
  rw [tendsto_order]
  constructor
  · intro p hp
    obtain ⟨j, hj⟩ := ((chi_trap hk a b 0 (m * (m - 3) / 2)).eventually (lt_mem_nhds hp)).exists
    filter_upwards [(L 0 j).eventually (lt_mem_nhds hj)] with n hn
    exact hn.trans_le (mean_mono fun H => trap_zero _ _ _ _)
  · intro p hp
    obtain ⟨j, hj⟩ := ((chi_trap hk a b 1 (m * (m - 3) / 2)).eventually (gt_mem_nhds hp)).exists
    filter_upwards [(L 1 j).eventually (gt_mem_nhds hj)] with n hn
    exact (mean_mono fun H => trap_one _ _ _ _).trans_lt hn

end DiagonalRare
