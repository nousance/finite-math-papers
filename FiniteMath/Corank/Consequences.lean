module

public import FiniteMath.Corank.FairSigns

@[expose] public section

/-! Conversions between formulations. The only imports are independent of the proof tree. -/

noncomputable section
namespace FairSigns
open Filter
open scoped Topology

/-- An explicit two-parameter little-o formulation, with exact recovery of the probability. -/
def Exponent : Prop :=
  ∃ e : ℕ → ℕ → ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ k : ℕ, 0 < k → k < n →
      tail n k = (2 : ℝ) ^ (-((n * k : ℕ) : ℝ) + e n k) ∧
      |e n k| ≤ ε * ((n * k : ℕ) : ℝ)

theorem rate_of_count (h : CountClaim) : Rate := by
  intro ε hε
  let δ := Real.log (1 + 2 * ε) / Real.log 2
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpos : 0 < δ := div_pos (Real.log_pos (by linarith)) hlog
  have base : (2 : ℝ) ^ (δ - 1) = (1 / 2 + ε) := by
    rw [Real.rpow_sub_one (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    unfold δ
    rw [mul_div_cancel₀ _ hlog.ne', Real.exp_log (by linarith)]
    ring
  obtain ⟨N, hN⟩ := h δ hpos
  refine ⟨N, fun n hn k hk hkn => ?_⟩
  rw [tail_eq_count hkn.le]
  obtain ⟨hl, hu, _⟩ := hN n k hn hk hkn
  constructor
  · rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      Nat.cast_mul, ← mul_assoc, neg_one_mul]
    exact hl
  · rw [← base, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul,
      ← mul_assoc, ← neg_sub]
    exact hu

theorem logLimit_of_sequence (h : SequenceClaim) : LogLimit := by
  intro k hk
  have hn := (h k hk).neg
  refine hn.congr' ?_
  filter_upwards [hk] with n hkn
  rw [tail_eq_count hkn.2.le, Nat.cast_mul, mul_comm _ (Real.log 2), neg_div, neg_neg]

theorem exponent_of_count (h : CountClaim) : Exponent := by
  refine ⟨fun n k => Real.log (tail n k) / Real.log 2 + ((n * k : ℕ) : ℝ), ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn k hk hkn => ?_⟩
  dsimp only
  rw [tail_eq_count hkn.le, Nat.cast_mul]
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hn' : 0 < n := hk.trans hkn
  have hnk : 0 < (n : ℝ) * k := by positivity
  obtain ⟨hl, _, herr⟩ := hN n k hn hk hkn
  have hp : 0 < count n k := lt_of_lt_of_le (by positivity) hl
  constructor
  · rw [← add_assoc, add_comm (-((n : ℝ) * k)), add_assoc, neg_add_cancel, add_zero,
      Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog.ne', Real.exp_log hp]
  · have heq : Real.log (count n k) / Real.log 2 + (n : ℝ) * k =
        -((-Real.log (count n k)) / (Real.log 2 * ((n : ℝ) * k)) - 1) * ((n : ℝ) * k) := by
      field_simp
      ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hnk]
    exact mul_le_mul_of_nonneg_right herr hnk.le

/-- The finite supremum in the uniform logarithmic statement. -/
def UniformLogLimit : Prop :=
  Tendsto (fun n : ℕ => sSup {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
    x = |(-Real.log (tail n k)) / (Real.log 2 * ((n : ℝ) * k)) - 1|}) atTop (𝓝 0)

theorem uniformLogLimit_of_count (h : CountClaim) : UniformLogLimit := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with n hn hn'
  let err (k : ℕ) := |(-Real.log (tail n k)) / (Real.log 2 * ((n : ℝ) * k)) - 1|
  let E := {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ x = err k}
  have h1 : err 1 ∈ E := ⟨1, le_rfl, hn', rfl⟩
  have hub : ε / 2 ∈ upperBounds E := by
    rintro _ ⟨k, hk, hkn, rfl⟩
    unfold err
    rw [tail_eq_count hkn.le]
    exact (hN n k hn hk hkn).2.2
  have hpos : 0 ≤ sSup E := (abs_nonneg _).trans (le_csSup ⟨_, hub⟩ h1)
  change dist (sSup E) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos]
  exact (csSup_le ⟨_, h1⟩ hub).trans_lt (by linarith)

end FairSigns
