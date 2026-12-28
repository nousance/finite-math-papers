module

public import FiniteMath.FiniteLaw.Moving.Fourier
public import FiniteMath.FiniteLaw.JSSShannonDense

/-! A single entropy margin works on an entire neighbourhood. Use a positive
tilt fixed at the limiting law, then continuity of its power sum, including
at zero weights. Neither the logarithmic information nor the least positive
weight needs a uniform bound. -/

@[expose] public section
noncomputable section
namespace JSS.Moving
open Filter Finset Shannon
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ}
    {q r B : ℕ} [Fact q.Prime] {A : ι → ℤ_[q]} {δ h θ : ℝ}

theorem Law.lt_one (law : Law w) (two : Two w) (i : ι) : w i < 1 := by
  have : ∃ j, j ≠ i ∧ 0 < w j := by
    obtain ⟨x,y,xy,hx,hy⟩ := two
    by_cases e : x = i
    · exact ⟨y,e ▸ xy.symm,hy⟩
    · exact ⟨x,e,hx⟩
  obtain ⟨j,hj,hj'⟩ := this
  have hs : (∑ x, if x = i then w x else 0) < ∑ x, w x := by
    apply sum_lt_sum
    · intro x _
      split
      · exact le_rfl
      · exact law.1 x
    · exact ⟨j, mem_univ _, by simp [hj,hj']⟩
  simpa [law.2] using hs

theorem atom_scale (law : Law w) (hw : Two w) (hh : 0 < h) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ h ∧ ∀ᶠ v in near w, ∀ i, v i ≤ (q : ℝ) ^ (-(κ / 2)) := by
  obtain ⟨i,_,_,hi,_⟩ := id hw
  have : Nonempty ι := ⟨i⟩
  obtain ⟨p, _, hmax⟩ := exists_max_image univ w univ_nonempty
  have hmax' := hi.trans_le (hmax i (mem_univ _))
  obtain ⟨c,hc,hc1⟩ := exists_between (law.lt_one hw p)
  have hpos := hmax'.trans hc
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos hq
  let κ₀ := -2 * Real.log c / Real.log q
  have hk0 : 0 < κ₀ := div_pos (by nlinarith [Real.log_neg hpos hc1]) hlq
  have he : (q : ℝ) ^ (-(κ₀ / 2)) = c := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)]
    have hexp : Real.log (q : ℝ) * -(κ₀ / 2) = Real.log c := by
      dsimp [κ₀]
      field_simp
    rw [hexp, Real.exp_log hpos]
  refine ⟨min h κ₀, lt_min hh hk0, min_le_left _ _, eventually_all.mpr ?_⟩
  intro j
  filter_upwards [(coordinate w j).eventually_lt_const ((hmax j (mem_univ _)).trans_lt hc)]
    with v hv
  refine hv.le.trans ?_
  rw [← he]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  linarith [min_le_right h κ₀]

private theorem power_sum (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (t s : ℝ) :
    tilt v t s = ∑ i, v i * (v i ^ s * Real.exp (s*t)) := by
  apply sum_congr rfl
  intro i _
  rcases (hv i).eq_or_lt with e | e
  · simp [← e]
  · rw [Real.rpow_def_of_pos e, mul_add, Real.exp_add, mul_comm s (Real.log _)]

theorem tilt_limit (law : Law w) (t s : ℝ) (hs : 0 < s) :
    Tendsto (fun v => tilt v t s) (near w) (𝓝 (tilt w t s)) := by
  have c : Continuous (fun v : ι → ℝ => ∑ i, v i * (v i ^ s * Real.exp (s*t))) := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).mul (((continuous_apply i).rpow_const (fun _ => Or.inr hs.le)).mul
      continuous_const)
  rw [power_sum w law.1 t s]
  refine (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_positive w] with v hv
  exact (power_sum v (fun i => (hv.1 i).le) _ _).symm

theorem bad_rate (law : Law w) (ht : (1 - δ / 4) * h * Real.log q < entropy w) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ᶠ v in near w, ∀ a : ℕ,
      (∑ x : Fin a → ι, if ¬firstTypical v q δ h x then maskWeight v x else 0) ≤
        (q : ℝ) ^ (-(ν * a)) := by
  let t := (1 - δ / 4) * h * Real.log q
  have hsum := law.2
  have hderiv := tilt_deriv_zero hsum t
  have he := hderiv.tendsto_slope_zero_right.eventually_lt_const (by exact sub_neg.mpr ht : t - entropy w < 0)
  have hex : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ tilt w t s < 1 := by
    filter_upwards [he, eventually_mem_nhdsWithin] with s he hs
    have hs' : 0 < s := hs
    simp only [zero_add, smul_eq_mul, tilt_zero hsum] at he
    exact ⟨hs', by nlinarith [inv_pos.mpr hs']⟩
  obtain ⟨s, hs, hlt⟩ := hex.exists
  obtain ⟨c,hc0,hc'⟩ := exists_between (max_lt zero_lt_one hlt)
  obtain ⟨hc,hsc⟩ := max_lt_iff.mp hc0
  have hq : 1 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hq0 := zero_lt_one.trans hq
  let ν := -Real.log c / Real.log q
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq
  refine ⟨ν, div_pos (neg_pos.mpr (Real.log_neg hc hc')) hlogq, ?_⟩
  filter_upwards [eventually_positive w,(tilt_limit law t s hs).eventually_lt_const hsc] with v hv hu
  intro a
  have hcap : firstCap q δ h a = Real.exp (-((1 - δ / 4) * h * Real.log q) * a) := by
    rw [firstCap, Real.rpow_def_of_pos hq0]
    congr 1
    ring
  have hbase : (q : ℝ) ^ (-ν) = c := by
    rw [Real.rpow_def_of_pos hq0]
    have he : Real.log (q : ℝ) * -ν = Real.log c := by
      dsimp [ν]
      field_simp
    rw [he, Real.exp_log hc]
  rw [← neg_mul, Real.rpow_mul_natCast hq0.le, hbase]
  have hn : 0 ≤ tilt v t s := sum_nonneg (fun i _ => mul_nonneg (hv.1 i).le (Real.exp_pos _).le)
  simpa only [firstTypical, not_le, hcap] using
    (mask_upper_tail hv.1 hs.le t a).trans (pow_le_pow_left₀ hn hu.le a)

end JSS.Moving
