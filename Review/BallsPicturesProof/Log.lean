module

public import Review.BallsLeadersProof.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! The largest ball at radius one on the scale of base-two logarithms. -/

noncomputable section
namespace BallsPictures
open Finset BallsWeights BallsLeaders Filter Topology
open BallsSigns (Table)
open BallsConc (HalfFull)
open scoped Classical Real

/-- The largest size. -/
def most (r n : ℕ) : ℕ := ({X : Table n | HalfFull X} : Finset (Table n)).sup fun X => #(ball r X)

theorem most_eq {r : ℕ} (hr : 1 ≤ r) : ∃ N : ℕ, ∀ h : ℕ, N ≤ h → most r (2 * h) = #(ball r (turned (2 * h) 0)) := by
  obtain ⟨N, H⟩ := three hr
  refine ⟨N, fun h hh => ?_⟩
  obtain ⟨⟨a0, -, -⟩, b2, b4, c⟩ := H h hh
  refine le_antisymm (Finset.sup_le fun X hX => ?_) (le_sup (f := fun X => #(ball r X)) (mem_filter.mpr ⟨mem_univ _, a0⟩))
  rcases c X (mem_filter.mp hX).2 with c | c | c | c
  · exact (ball_equivalent c).le
  · have := ball_equivalent (r := r) c; omega
  · have := ball_equivalent (r := r) c; omega
  · omega

theorem log_lead (n : ℕ) (hn : 1 ≤ n) : Real.logb 2 (leading 1 n) = 2 * n - Real.logb 2 n + Real.logb 2 (2 / π) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : leading 1 n = (2 / π) * (n : ℝ)⁻¹ * 2 ^ (2 * n) := by
    unfold leading
    have h : (((1 : ℕ) : ℝ) + 1) ^ ((((1 : ℕ) : ℝ) + 1) / 2) = 2 := by norm_num
    rw [h]
    have h4 : ((((1 : ℕ) : ℝ) + 1) * 2 ^ 1) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    rw [h4]
    simp only [if_true, Nat.factorial_one, Nat.cast_one, pow_one]
    field_simp; norm_num
  rw [e, Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity), Real.logb_inv, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  push_cast; ring

theorem log_most : Tendsto (fun h : ℕ => Real.logb 2 (most 1 (2 * h)) - (2 * (2 * h : ℕ) - Real.logb 2 (2 * h : ℕ))) atTop
    (𝓝 (Real.logb 2 (2 / π))) := by
  obtain ⟨N, H⟩ := most_eq (r := 1) le_rfl
  have l := limit_center (r := 1) le_rfl
  have g : Tendsto (fun h : ℕ => Real.logb 2 ((#(ball 1 (turned (2 * h) 0)) : ℝ) / leading 1 (2 * h)) + Real.logb 2 (2 / π)) atTop
      (𝓝 (Real.logb 2 1 + Real.logb 2 (2 / π))) :=
    ((Real.continuousAt_logb one_ne_zero).tendsto.comp l).add_const _
  rw [Real.logb_one, zero_add] at g
  refine g.congr' ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with h hh
  have h1 : 1 ≤ h := (le_max_right _ _).trans hh
  have B : (0 : ℝ) < #(ball 1 (turned (2 * h) 0)) := by exact_mod_cast ball_pos (r := 1) _
  have L : leading 1 (2 * h) ≠ 0 := by
    have : (0 : ℝ) < (2 * h : ℕ) := by exact_mod_cast (by omega : 0 < 2 * h)
    unfold leading; norm_num; positivity
  rw [H h ((le_max_left _ _).trans hh), Real.logb_div B.ne' L, log_lead _ (by omega)]
  ring

end BallsPictures
