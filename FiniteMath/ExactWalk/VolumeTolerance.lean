module

public import FiniteMath.ExactWalk.VolumeBase
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Balancing to any positive tolerance

For an exposed column with diagonal projection entry x, stretching by c
multiplies the product of the two basis volumes by the factor
c² / (1 + (c² - 1) x)². A common factor greater than one applies
outside any fixed interval about one half.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

private theorem gain_below {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hs : a + b = 1) (hx : 0 ≤ x) (hxa : x < a) :
    1 / (4*a*b) * (1 + (b/a - 1) * x)^2 < b/a := by
  have hb := ha.trans hab
  have hratio : 0 < b/a - 1 := sub_pos.mpr ((one_lt_div ha).mpr hab)
  have hstep : 1 + (b/a - 1) * x < 2*b := by
    calc
      _ < 1 + (b/a - 1) * a := add_lt_add_right (mul_lt_mul_of_pos_left hxa hratio) _
      _ = 2*b := by rw [sub_mul, div_mul_cancel₀ _ ha.ne']; linarith
  calc
    _ < 1 / (4*a*b) * (2*b)^2 := by
      exact mul_lt_mul_of_pos_left ((sq_lt_sq₀ (by positivity) (by positivity)).mpr hstep)
        (by positivity)
    _ = _ := by field_simp; ring

private theorem gain_above {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hs : a + b = 1) (hx : x ≤ 1) (hbx : b < x) :
    1 / (4*a*b) * (1 + (a/b - 1) * x)^2 < a/b := by
  have hb := ha.trans hab
  have h := gain_below ha hab hs (sub_nonneg.mpr hx) (by linarith : 1 - x < a)
  have hswap : 1 + (a/b - 1) * x = a/b * (1 + (b/a - 1) * (1 - x)) := by
    field_simp
    ring
  rw [hswap, mul_pow, mul_left_comm]
  refine (mul_lt_mul_of_pos_left h (by positivity : 0 < (a/b)^2)).trans_eq ?_
  field_simp

/-- The endpoint-optimal stretch has squared factor b/a at the low end
and a/b at the high end, for a = 1/2 - ε and b = 1/2 + ε. -/
theorem tolerance_gain_explicit {ε : ℝ} (he : 0 < ε) (he' : ε < 1 / 2) :
    1 < 1 / (1 - 4*ε^2) ∧
    ∀ x : ℝ, (0 ≤ x ∧ x ≤ 1) → ¬ (1/2 - ε ≤ x ∧ x ≤ 1/2 + ε) →
      ∃ c : ℝ, 0 < c ∧ 1 / (1 - 4*ε^2) * (1 + (c^2 - 1) * x)^2 < c^2 := by
  let a := 1/2 - ε
  let b := 1/2 + ε
  have ha : 0 < a := sub_pos.mpr he'
  have hab : a < b := by unfold a b; linarith
  have hb := ha.trans hab
  have hs : a + b = 1 := by unfold a b; ring
  have hprod : 1 - 4*ε^2 = 4*a*b := by unfold a b; ring
  have hp : 0 < 1 - 4*ε^2 := hprod.symm ▸ (by positivity : 0 < 4*a*b)
  refine ⟨(one_lt_div hp).mpr (by nlinarith [sq_pos_of_pos he]), ?_⟩
  intro x hx hout
  rw [hprod]
  rcases lt_or_ge x a with hlo | hlo
  · refine ⟨Real.sqrt (b/a), by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    exact gain_below ha hab hs hx.1 hlo
  · have hhi : b < x := lt_of_not_ge (fun h => hout ⟨hlo, h⟩)
    refine ⟨Real.sqrt (a/b), by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    exact gain_above ha hab hs hx.2 hhi

/-- Choose a single multiplicative gain before seeing the unbalanced coordinate. -/
theorem tolerance_gain {ε : ℝ} (he : 0 < ε) (he' : ε < 1 / 2) :
    ∃ g : ℝ, 1 < g ∧ ∀ x : ℝ, (0 ≤ x ∧ x ≤ 1) → ¬ (1/2 - ε ≤ x ∧ x ≤ 1/2 + ε) →
      ∃ c : ℝ, 0 < c ∧ g * (1 + (c^2 - 1) * x)^2 < c^2 :=
  ⟨_, tolerance_gain_explicit he he'⟩

end LazyWalk.Exact
