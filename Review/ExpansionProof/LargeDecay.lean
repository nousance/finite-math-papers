module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Exponential decay of the sum over the bordered squares

There are at most two tests at each size. For one test we pay for the old
square being singular, the modular atom exception, and a union over at most
j² deficient primes after exposing the old square.
-/

noncomputable section
namespace FiniteMath.Boundary.Large

open Filter

def cost (z c d e : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(d * j)) + Real.exp (-(e * j)) +
    (j : ℝ) ^ 2 * max (16 / z) (Real.exp (-(c * j)))

private lemma cost_le {m j : ℕ} (hm : 2 ≤ m) (hj : m / 2 ≤ j) (hjm : j ≤ m)
    {t c d e a : ℝ} (ha : 0 < a) (ht : a ≤ t) (hc : 3 * a ≤ c)
    (hd : 3 * a ≤ d) (he : 3 * a ≤ e) :
    cost (Real.exp (t * m)) c d e j ≤ 18 * (m : ℝ) ^ 2 * Real.exp (-(a * m)) := by
  have h3 : (m : ℝ) ≤ 3 * j := by exact_mod_cast (show m ≤ 3 * j by omega)
  have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm'
  have hu {s : ℝ} (hs : 3 * a ≤ s) : Real.exp (-(s * j)) ≤ Real.exp (-(a * m)) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left h3 ha.le,
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) j)]
  have hmax : max (16 / Real.exp (t * m)) (Real.exp (-(c * j))) ≤
      16 * Real.exp (-(a * m)) := by
    refine max_le ?_ ((hu hc).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))
    rw [div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))) (by norm_num)
  unfold cost
  calc
    _ ≤ Real.exp (-(a * m)) + Real.exp (-(a * m)) +
        (m : ℝ) ^ 2 * (16 * Real.exp (-(a * m))) :=
      add_le_add (add_le_add (hu hd) (hu he))
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hjm' _)
          hmax (le_max_of_le_right (Real.exp_pos _).le) (by positivity))
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(a * m))).le]

private lemma sum_eventually {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 1) *
      (18 * (m : ℝ) ^ 2 * Real.exp (-(a * m)) + 18 * (m : ℝ) ^ 2 * Real.exp (-(a * m))) ≤
      Real.exp (-(a / 2 * m)) := by
  have h := ((isLittleO_pow_exp_pos_mul_atTop 3 (half_pos ha)).const_mul_left 72).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop 1] with m hm h1
  change ‖72 * (m : ℝ) ^ 3‖ ≤ 1 * ‖Real.exp (a / 2 * m)‖ at hm
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast h1
  calc
    _ ≤ (2 * (m : ℝ)) *
        (18 * (m : ℝ) ^ 2 * Real.exp (-(a * m)) + 18 * (m : ℝ) ^ 2 * Real.exp (-(a * m))) :=
      mul_le_mul_of_nonneg_right (by linarith only [hm']) (by positivity)
    _ = 72 * (m : ℝ) ^ 3 * Real.exp (-(a * m)) := by ring
    _ ≤ Real.exp (a / 2 * m) * Real.exp (-(a * m)) :=
      mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- A common budget for any row or column tested between floor(m/2) and m. -/
theorem costs_eventually (t c d e : ℝ) (ht : 0 < t) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop, ∃ B : ℝ, 0 ≤ B ∧
      (∀ j : ℕ, m / 2 ≤ j → j ≤ m → cost (Real.exp (t * m)) c d e j ≤ B) ∧
      ((m : ℝ) + 1) * (B + B) ≤ Real.exp (-(a * m)) := by
  let a := min t (min (c / 3) (min (d / 3) (e / 3)))
  have ha : 0 < a := by unfold a; positivity
  have hmins : a ≤ t ∧ a ≤ c / 3 ∧ a ≤ d / 3 ∧ a ≤ e / 3 := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff]
  obtain ⟨hat,hac,had,hae⟩ := hmins
  refine ⟨a / 2, half_pos ha, ?_⟩
  filter_upwards [sum_eventually ha, eventually_ge_atTop 2] with m hsum hm
  refine ⟨18 * (m : ℝ) ^ 2 * Real.exp (-(a * m)), by positivity,
    fun j hj hjm => cost_le hm hj hjm ha hat ?_ ?_ ?_, hsum⟩
  · linarith only [hac]
  · linarith only [had]
  · linarith only [hae]

end FiniteMath.Boundary.Large
end
