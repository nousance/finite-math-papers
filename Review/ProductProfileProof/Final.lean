module

public import Review.ProductProfileProof.Total
public import Review.ProductQuotaProof.Limits
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # The limits -/

noncomputable section
namespace SignProjection.Profile

open Set Filter Asymptotics Topology SignProjection.Front SignProjection.Support SignProjection.Quota

/-- The largest power of two up to `2d/3`, divided by `d`. -/
def level (d : ℕ) : ℝ := (2 : ℝ)^⌊Real.logb 2 (2*d/3)⌋ / d

theorem floor_power {x : ℝ} (h : 0 < x) :
    (2 : ℝ)^⌊Real.logb 2 x⌋ ≤ x ∧ x < 2 * (2 : ℝ)^⌊Real.logb 2 x⌋ := by
  have e : (2 : ℝ)^(Real.logb 2 x) = x := Real.rpow_logb (by norm_num) (by norm_num) h
  constructor
  · have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (Int.floor_le (Real.logb 2 x))
    rwa [e, Real.rpow_intCast] at this
  · have := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (Int.lt_floor_add_one (Real.logb 2 x))
    rw [e, Real.rpow_add (by norm_num), Real.rpow_intCast, Real.rpow_one] at this
    linarith

theorem level_range {d : ℕ} (h : 1 ≤ d) : 1/3 < level d ∧ level d ≤ 2/3 := by
  have dp : (0 : ℝ) < d := by exact_mod_cast h
  obtain ⟨h1, h2⟩ := floor_power (x := 2*d/3) (by positivity)
  rw [level]
  constructor
  · rw [lt_div_iff₀ dp]; linarith
  · rw [div_le_iff₀ dp]; linarith

theorem level_eq {d e : ℕ} (h1 : d < 3 * 2^e) (h2 : 3 * 2^e ≤ 2 * d) :
    level d = 2^e / d := by
  have dp : (0 : ℝ) < d := by
    have : 0 < 2^e := by positivity
    exact_mod_cast (by omega : 0 < d)
  have r1 : (d : ℝ) < 3 * 2^e := by exact_mod_cast h1
  have r2 : (3 : ℝ) * 2^e ≤ 2 * d := by exact_mod_cast h2
  have x0 : (0 : ℝ) < 2*d/3 := by positivity
  have : ⌊Real.logb 2 (2*d/3)⌋ = (e : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [Real.le_logb_iff_rpow_le (by norm_num) x0, Real.rpow_natCast]; linarith
    · rw [Real.logb_lt_iff_lt_rpow (by norm_num) x0, Real.rpow_add (by norm_num),
        Real.rpow_natCast, Real.rpow_one]; linarith
  rw [level, this, zpow_natCast]

theorem exists_level {d : ℕ} (h : 2 ≤ d) : ∃ e : ℕ, d < 3 * 2^e ∧ 3 * 2^e ≤ 2 * d := by
  refine ⟨Nat.log 2 (2*d/3), ?_, ?_⟩
  · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2*d/3)
    rw [pow_succ] at this; omega
  · have := Nat.pow_log_le_self 2 (x := 2*d/3) (by omega)
    omega

/-- The number of positions. -/
def positions (d : ℕ) : ℕ := {p : ℕ × ℕ | 0 < Spanning.basics d p.1 p.2}.ncard

theorem positions_finite (d : ℕ) : {p : ℕ × ℕ | 0 < Spanning.basics d p.1 p.2}.Finite := by
  refine ((finite_Iic (2^d)).prod (finite_Iic (2^d))).subset fun p hp => ?_
  obtain ⟨-, -, q, hq, h1, h2⟩ := basics_pos.1 hp
  have := reach_le (front_reach hq)
  simp only at h1 h2
  exact ⟨mem_Iic.2 (by omega), mem_Iic.2 (by omega)⟩

/-- The quotient in the theorem. -/
def share (d : ℕ) : ℝ := positions d / ((d : ℝ)^2 * 2^d)

theorem eventually_big : ∃ N, ∀ d, N ≤ d → Big d := by
  obtain ⟨N, hN⟩ := eventually_large
  have t := log_div_tendsto.eventually_lt_const (show (0 : ℝ) < 1/480 by norm_num)
  obtain ⟨N', hN'⟩ := eventually_atTop.1 t
  refine ⟨max N (max N' 3), fun d hd => ⟨hN d (by omega), ?_⟩⟩
  have := hN' d (by omega)
  have := slack_le (m := d) (by omega)
  linarith

theorem share_close : ∃ N, ∀ d, N ≤ d →
    |share d - shape (level d)| ≤ 1620 * (Real.log d / d) := by
  obtain ⟨N, hN⟩ := eventually_big
  refine ⟨max N 3, fun d hd => ?_⟩
  have d3 : 3 ≤ d := (le_max_right _ _).trans hd
  obtain ⟨e, h1, h2⟩ := exists_level (d := d) (by omega)
  have key := positions_close (hN d ((le_max_left _ _).trans hd)) h1 h2
  have dp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have D : (0 : ℝ) < (d : ℝ)^2 * 2^d := by positivity
  have one : 1 ≤ Real.log d := by
    rw [Real.le_log_iff_exp_le dp]
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ d := by exact_mod_cast d3
    linarith
  have lg : ((Nat.log 2 d : ℕ) : ℝ) + 1 ≤ 3 * Real.log d := by
    have h := window_log (m := d) (by omega)
    rw [window] at h; push_cast at h; linarith
  rw [level_eq h1 h2]
  have e1 : share d - shape (2^e / d) =
      ((positions d : ℝ) - d^2 * 2^d * shape (2^e / d)) / (d^2 * 2^d) := by
    rw [share]; field_simp
  rw [e1, abs_div, abs_of_pos D, div_le_iff₀ D]
  refine key.trans ?_
  have : (540 : ℝ) * d * ((Nat.log 2 d : ℕ) + 1) ≤ 540 * d * (3 * Real.log d) :=
    mul_le_mul_of_nonneg_left lg (by positivity)
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
  field_simp; ring

theorem share_bigO : (fun d : ℕ => share d - shape (level d)) =O[atTop]
    fun d : ℕ => Real.log d / d := by
  obtain ⟨N, hN⟩ := share_close
  refine IsBigO.of_bound 1620 (eventually_atTop.2 ⟨max N 1, fun d hd => ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hN d ((le_max_left _ _).trans hd)).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

/-- Along a sequence with constant level. -/
theorem share_limit {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) {l x : ℝ}
    (hl : ∀ᶠ j in atTop, level (u j) = l) (hx : shape l = x) :
    Tendsto (fun j => share (u j)) atTop (𝓝 x) := by
  have t := (share_bigO.trans_tendsto log_div_tendsto).comp hu
  have t := t.add_const x
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [hl] with j hj
  simp only [Function.comp_apply]
  rw [hj, hx]; ring

theorem two_pow_top : Tendsto (fun j : ℕ => 2^j) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.lt_two_pow_self.le) tendsto_id

theorem limit_two : Tendsto (fun j => share (2^j)) atTop (𝓝 (3/8)) := by
  refine share_limit (l := 1/2) two_pow_top ?_
    (by norm_num [shape])
  filter_upwards [eventually_ge_atTop 1] with j hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [level_eq (e := n) (by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega)
    (by rw [pow_succ]; omega)]
  push_cast; rw [pow_succ]; field_simp

theorem limit_three : Tendsto (fun j => share (3 * 2^j)) atTop (𝓝 (41/108)) := by
  refine share_limit (l := 2/3) ?_ ?_ (by norm_num [shape])
  · exact tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (by norm_num))
      two_pow_top
  · refine Eventually.of_forall fun j => ?_
    rw [level_eq (e := j+1) (by rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega)
      (by rw [pow_succ]; omega)]
    push_cast; rw [pow_succ]; field_simp

end SignProjection.Profile
