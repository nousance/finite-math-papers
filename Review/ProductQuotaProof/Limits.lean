module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Review.ProductQuotaProof.Balanced

@[expose] public section

/-! # The two limits -/

noncomputable section
namespace SignProjection.Quota

open Filter Topology Real

/-- The sequence stays close to the interval `[L, U]` and comes close to both ends. -/
structure Spread (u : ℕ → ℝ) (L U : ℝ) : Prop where
  low : ∀ ε > 0, ∀ᶠ m in atTop, L - ε ≤ u m
  high : ∀ ε > 0, ∀ᶠ m in atTop, u m ≤ U + ε
  first : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (u ∘ φ) atTop (𝓝 L)
  second : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (u ∘ φ) atTop (𝓝 U)

namespace Spread

variable {u : ℕ → ℝ} {L U : ℝ} (s : Spread u L U)
include s

theorem limits : liminf u atTop = L ∧ limsup u atTop = U := by
  have above : atTop.IsBoundedUnder (· ≤ ·) u := ⟨U + 1, s.high 1 one_pos⟩
  have below : atTop.IsBoundedUnder (· ≥ ·) u := ⟨L - 1, s.low 1 one_pos⟩
  obtain ⟨φ, hφ, tφ⟩ := s.first
  obtain ⟨ψ, hψ, tψ⟩ := s.second
  constructor
  · apply le_antisymm
    · have h := liminf_le_liminf_of_le (u := u) (show map φ atTop ≤ atTop from hφ) below
        (show (map φ atTop).IsCoboundedUnder (· ≥ ·) u from
          tφ.isBoundedUnder_le.isCoboundedUnder_ge)
      refine h.trans_eq ?_
      exact tφ.liminf_eq
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have := le_liminf_of_le above.isCoboundedUnder_ge (s.low ε hε)
      linarith
  · apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      exact limsup_le_of_le below.isCoboundedUnder_le (s.high ε hε)
    · have h := limsup_le_limsup_of_le (u := u) (show map ψ atTop ≤ atTop from hψ)
        (show (map ψ atTop).IsCoboundedUnder (· ≤ ·) u from
          tψ.isBoundedUnder_ge.isCoboundedUnder_le) above
      refine le_trans (le_of_eq ?_) h
      exact tψ.limsup_eq.symm

theorem mul {c : ℕ → ℝ} {a : ℝ} (pos : 0 < a) (hc : Tendsto c atTop (𝓝 a)) :
    Spread (fun m => u m * c m) (L * a) (U * a) := by
  have small : Tendsto (fun m => u m * (c m - a)) atTop (𝓝 0) := by
    have t : Tendsto (fun m => c m - a) atTop (𝓝 0) := by simpa using hc.sub_const a
    have b : ∀ᶠ m in atTop, |u m| ≤ |L| + |U| + 1 := by
      filter_upwards [s.low 1 one_pos, s.high 1 one_pos] with m h1 h2
      rw [abs_le]
      have := neg_abs_le L; have := le_abs_self U
      have := abs_nonneg L; have := abs_nonneg U
      constructor <;> linarith
    refine squeeze_zero_norm' (a := fun m => (|L| + |U| + 1) * |c m - a|) ?_ ?_
    · filter_upwards [b] with m h
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    · simpa using (t.abs).const_mul (|L| + |U| + 1)
  have e (m : ℕ) : u m * c m = u m * a + u m * (c m - a) := by ring
  constructor
  · intro ε hε
    filter_upwards [s.low (ε/2/a) (by positivity),
      small.eventually_const_lt (show -(ε/2) < 0 by linarith)] with m h1 h2
    have h3 := mul_le_mul_of_nonneg_right h1 pos.le
    rw [sub_mul, div_mul_cancel₀ _ pos.ne'] at h3
    rw [e]; linarith
  · intro ε hε
    filter_upwards [s.high (ε/2/a) (by positivity),
      small.eventually_lt_const (show 0 < ε/2 by linarith)] with m h1 h2
    have h3 := mul_le_mul_of_nonneg_right h1 pos.le
    rw [add_mul, div_mul_cancel₀ _ pos.ne'] at h3
    rw [e]; linarith
  · obtain ⟨φ, h, t⟩ := s.first
    exact ⟨φ, h, t.mul (hc.comp h)⟩
  · obtain ⟨φ, h, t⟩ := s.second
    exact ⟨φ, h, t.mul (hc.comp h)⟩

theorem congr {v : ℕ → ℝ} (h : ∀ᶠ m in atTop, u m = v m) : Spread v L U := by
  constructor
  · intro ε hε
    filter_upwards [s.low ε hε, h] with m a b
    rwa [← b]
  · intro ε hε
    filter_upwards [s.high ε hε, h] with m a b
    rwa [← b]
  · obtain ⟨φ, a, t⟩ := s.first
    exact ⟨φ, a, t.congr' ((a.eventually h).mono fun _ h => h)⟩
  · obtain ⟨φ, a, t⟩ := s.second
    exact ⟨φ, a, t.congr' ((a.eventually h).mono fun _ h => h)⟩

/-- The sequence one place later. -/
theorem shift : Spread (fun d => u (d-1)) L U := by
  have t : Tendsto (fun d : ℕ => d - 1) atTop atTop := tendsto_sub_atTop_nat 1
  constructor
  · exact fun ε hε => t.eventually (s.low ε hε)
  · exact fun ε hε => t.eventually (s.high ε hε)
  · obtain ⟨φ, a, h⟩ := s.first
    exact ⟨fun n => φ n + 1, tendsto_atTop_mono (fun n => Nat.le_succ _) a, by simpa [Function.comp_def] using h⟩
  · obtain ⟨φ, a, h⟩ := s.second
    exact ⟨fun n => φ n + 1, tendsto_atTop_mono (fun n => Nat.le_succ _) a, by simpa [Function.comp_def] using h⟩

end Spread

theorem log_div_tendsto : Tendsto (fun m : ℕ => log m / m) atTop (𝓝 0) :=
  (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

/-- The largest smaller count divided by `sqrt (m 2^m)`. -/
theorem best_spread {M : ℕ → ℕ} (best : ∀ m, Best m (M m)) :
    Spread (fun m => M m / √(m * 2^m)) (1/2) (1/√2) := by
  obtain ⟨C, N, hC, bounds⟩ := best_bounds
  have s2 : (0 : ℝ) < √2 := sqrt_pos.2 (by norm_num)
  have sq2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  let t : ℕ → ℝ := fun m => 1/√2 * 2 ^ (-off m)
  have lead_t {m : ℕ} (pos : 0 < m) : lead m / √(m * 2^m) = t m := by
    have p : 0 < √((m : ℝ) * 2^m) := sqrt_pos.2 (by positivity)
    rw [lead_eq pos, div_eq_iff p.ne', show (m : ℝ)/2 * 2^m = (m * 2^m)/2 by ring, sqrt_div (by positivity)]
    simp only [t]; ring
  have half : (2 : ℝ) ^ (-(1/2) : ℝ) = 1/√2 := by
    rw [rpow_neg (by norm_num), ← sqrt_eq_rpow, one_div]
  have tlow (m : ℕ) : 1/2 ≤ t m := by
    have : (1 : ℝ)/2 = 1/√2 * (1/√2) := by rw [div_mul_div_comm, sq2]; norm_num
    rw [this, ← half]
    simp only [t]
    rw [half]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← half]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [off_half m])
  have thigh (m : ℕ) : t m ≤ 1/√2 := by
    refine mul_le_of_le_one_right (by positivity) ?_
    exact rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp [off])
  have key : ∀ m, max N 1 ≤ m → t m ≤ M m / √(m * 2^m) ∧
      M m / √(m * 2^m) ≤ t m + C * (log m / m) := by
    intro m hm
    have pos : 0 < m := (le_max_right N 1).trans hm
    obtain ⟨a, b⟩ := bounds m ((le_max_left _ _).trans hm) _ (best m)
    have p : 0 < √((m : ℝ) * 2^m) := sqrt_pos.2 (by positivity)
    rw [← lead_t pos]
    refine ⟨div_le_div_of_nonneg_right a p.le, ?_⟩
    have ln : 0 ≤ log m / m := div_nonneg (log_nonneg (by exact_mod_cast pos)) (by positivity)
    have h1 : lead m / √(m * 2^m) ≤ 1 := by
      rw [lead_t pos]
      refine (thigh m).trans ?_
      rw [div_le_one s2]
      exact one_le_sqrt.2 (by norm_num)
    calc _ ≤ (1 + C * (log m / m)) * lead m / √(m * 2^m) := div_le_div_of_nonneg_right b p.le
      _ = lead m / √(m * 2^m) + C * (log m / m) * (lead m / √(m * 2^m)) := by ring
      _ ≤ _ := by nlinarith [mul_nonneg hC.le ln]
  have err : Tendsto (fun m : ℕ => C * (log m / m)) atTop (𝓝 0) := by
    simpa using log_div_tendsto.const_mul C
  have along {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {l : ℝ} (h : ∀ᶠ j in atTop, t (φ j) = l) :
      Tendsto ((fun m => M m / √(m * 2^m)) ∘ φ) atTop (𝓝 l) := by
    have e := err.comp hφ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => l)
      (h := fun j => l + C * (log (φ j) / φ j)) tendsto_const_nhds ?_ ?_ ?_
    · simpa using e.const_add l
    · filter_upwards [h, hφ.eventually_ge_atTop (max N 1)] with j hj hm
      rw [← hj]; exact (key _ hm).1
    · filter_upwards [h, hφ.eventually_ge_atTop (max N 1)] with j hj hm
      rw [← hj]; exact (key _ hm).2
  have grow (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) : Tendsto (fun j => 2^(f j)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)).comp hf
  have linear (c : ℕ) : Tendsto (fun j : ℕ => 2*j + c) atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [id]; omega) tendsto_id
  constructor
  · intro ε hε
    filter_upwards [eventually_ge_atTop (max N 1)] with m hm
    linarith [(key m hm).1, tlow m]
  · intro ε hε
    filter_upwards [eventually_ge_atTop (max N 1), err.eventually_lt_const hε] with m hm h
    linarith [(key m hm).2, thigh m]
  · refine ⟨fun j => 2^(2*j), grow _ (linear 0), along (grow _ (linear 0)) ?_⟩
    filter_upwards [eventually_ge_atTop 1] with j hj
    change 1/√2 * 2 ^ (-off (2^(2*j))) = 1/2
    rw [off_even hj, half, div_mul_div_comm, sq2]; norm_num
  · refine ⟨fun j => 2^(2*j+1), grow _ (linear 1), along (grow _ (linear 1)) ?_⟩
    refine Eventually.of_forall fun j => ?_
    change 1/√2 * 2 ^ (-off (2^(2*j+1))) = 1/√2
    rw [off_odd, neg_zero, rpow_zero, mul_one]

end SignProjection.Quota
