module

public import FiniteMath.FiniteLaw.JSSTuning
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lengths and precision at large width

For all sufficiently large widths the three blocks and the pivots
partition the width exactly. Both the number of middle coordinates
and the independent tuple length grow at least linearly.
-/

noncomputable section
namespace JSS
open Filter

variable {δ h : ℝ} {i r n : ℕ}

theorem midLen_le (hδ : 0 < δ) (n : ℕ) : (midLen δ n : ℝ) ≤ δ * n / 16 :=
  Nat.floor_le (by positivity)

theorem lt_midLen_add_one (δ : ℝ) (n : ℕ) : δ * n / 16 < (midLen δ n : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem firstLen_le (δ : ℝ) (r n : ℕ) : firstLen δ r n ≤ n := by
  unfold firstLen
  omega

theorem tupleLen_le (hh : 0 < h) (b : ℕ) : (tupleLen h b : ℝ) ≤ h * b / 8 :=
  Nat.floor_le (by positivity)

theorem lt_tupleLen_add_one (h : ℝ) (b : ℕ) : h * b / 8 < (tupleLen h b : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem maxLevel_mul_le (hδ' : δ < 1 / 8) (hh : 0 < h) (hr : 1 ≤ r) (n : ℕ) :
    (maxLevel δ h r n : ℝ) * r ≤ (1 - δ) * h * n := by
  have hδ : 0 < 1 - δ := by linarith
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  exact (le_div_iff₀ hr').mp (Nat.floor_le (by positivity))

theorem lt_maxLevel_add_one_mul (δ h : ℝ) (hr : 1 ≤ r) (n : ℕ) :
    (1 - δ) * h * n < ((maxLevel δ h r n : ℝ) + 1) * r := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  exact (div_lt_iff₀ hr').mp (Nat.lt_floor_add_one _)

theorem level_mul_le (hδ' : δ < 1 / 8) (hh : 0 < h) (hr : 1 ≤ r)
    (hi : i ≤ maxLevel δ h r n) :
    ((i * r : ℕ) : ℝ) ≤ (1 - δ) * h * n := by
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg _)).trans
    (maxLevel_mul_le hδ' hh hr n)

theorem level_mul_le_width (hδ : 0 < δ) (hδ' : δ < 1 / 8)
    (hh : 0 < h) (hh' : h ≤ 1) (hr : 1 ≤ r) (hi : i ≤ maxLevel δ h r n) :
    i * r ≤ n := by
  apply (Nat.cast_le (α := ℝ)).mp
  refine (level_mul_le hδ' hh hr hi).trans ?_
  have hrate : (1 - δ) * h ≤ 1 :=
    (mul_le_of_le_one_left hh.le (by linarith)).trans hh'
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hrate

theorem tendsto_midLen (hδ : 0 < δ) : Tendsto (midLen δ) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ
  filter_upwards [hlim.eventually (eventually_ge_atTop ((16 : ℝ) * k))] with n hn
  exact Nat.le_floor (by linarith)

theorem tendsto_maxLevel (hδ' : δ < 1 / 8) (hh : 0 < h) (hr : 1 ≤ r) :
    Tendsto (maxLevel δ h r) atTop atTop := by
  have hp : 0 < (1 - δ) * h := mul_pos (by linarith) hh
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  apply tendsto_atTop.2
  intro k
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hp
  filter_upwards [hlim.eventually (eventually_ge_atTop ((k : ℝ) * r))] with n hn
  exact Nat.le_floor ((le_div_iff₀ hr').mpr hn)

theorem tendsto_tupleLen (hh : 0 < h) : Tendsto (tupleLen h) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hh
  filter_upwards [hlim.eventually (eventually_ge_atTop ((8 : ℝ) * k))] with b hb
  exact Nat.le_floor (by linarith)

theorem eventually_midLen_lower (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, δ * n / 32 ≤ (midLen δ n : ℝ) := by
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ
  filter_upwards [hlim.eventually (eventually_ge_atTop 32)] with n hn
  linarith [lt_midLen_add_one δ n]

theorem eventually_tupleLen_lower (hδ : 0 < δ) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, δ * h * n / 512 ≤ (tupleLen h (midLen δ n) : ℝ) := by
  have hlim := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (tendsto_midLen hδ)).const_mul_atTop hh
  filter_upwards [eventually_midLen_lower hδ,
    hlim.eventually (eventually_ge_atTop 16)] with n hb hn
  change 16 ≤ h * (midLen δ n : ℝ) at hn
  linarith [lt_tupleLen_add_one h (midLen δ n), mul_le_mul_of_nonneg_left hb hh.le]

/-- The first mask block retains at least a fraction 1 − δ/4 of the width. -/
theorem eventually_lengths (hδ : 0 < δ) (hδ' : δ < 1 / 8) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, r + firstLen δ r n + 2 * midLen δ n = n ∧
      (n : ℝ) - δ * n / 4 ≤ firstLen δ r n := by
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ
  filter_upwards [hlim.eventually (eventually_ge_atTop ((8 : ℝ) * r))] with n hn
  have hu : (r : ℝ) + 2 * midLen δ n ≤ δ * n / 4 := by
    linarith [midLen_le hδ n]
  have hw : r + 2 * midLen δ n ≤ n := by
    have hw' : (r : ℝ) + 2 * midLen δ n ≤ n := by
      linarith [mul_le_mul_of_nonneg_right hδ'.le (Nat.cast_nonneg (α := ℝ) n),
        Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hw'
  have he : r + firstLen δ r n + 2 * midLen δ n = n := by
    unfold firstLen
    omega
  refine ⟨he, ?_⟩
  have he' : (r : ℝ) + firstLen δ r n + 2 * midLen δ n = n := by exact_mod_cast he
  linarith

theorem eventually_firstLen_half (hδ : 0 < δ) (hδ' : δ < 1 / 8) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ firstLen δ r n := by
  filter_upwards [eventually_lengths hδ hδ' r] with n hn
  linarith [hn.2, mul_le_mul_of_nonneg_right hδ'.le (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

end JSS
