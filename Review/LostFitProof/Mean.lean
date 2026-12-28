module

public import Review.LostSampleProof.Empirical

@[expose] public section

/-!
# Empirical means of independent draws: second moment and deviations
-/

noncomputable section
open Finset MeasureTheory
open scoped Classical ENNReal
namespace LostFit
open LostSample

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Means of functions that see the draws only through f. -/
theorem draws_map (P : X → ℝ) (f : X → Y) {N : ℕ} (F : (Fin N → Y) → ℝ) :
    ∑ x : Fin N → X, draws P x * F (fun i => f (x i)) =
      ∑ y : Fin N → Y, draws (fun y => ∑ x with f x = y, P x) y * F y := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun x : Fin N → X => fun i => f (x i))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [draws, Finset.prod_univ_sum, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun x hx => ?_
  · ext x
    simp [Fintype.mem_piFinset, funext_iff]
  · have : (fun i => f (x i)) = y := by
      funext i
      simpa using (Fintype.mem_piFinset.mp hx i)
    rw [this]
    rfl

variable {P : X → ℝ}

theorem error_mean (P1 : ∑ x, P x = 1) (g : X → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ x : Fin N → X, draws P x * error P g x = 0 := by
  have N0 : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp only [error, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, draws_total P1, one_mul]
  simp only [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [draws_one P1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ N0,
    sub_self]

theorem error_change (P : X → ℝ) {g : X → ℝ} (hg : ∀ x y, g x - g y ≤ 1) {N : ℕ} (i : Fin N)
    (z : Fin N → X) (x y : X) :
    error P g (Function.update z i x) - error P g (Function.update z i y) ≤ 1/N := by
  have split (w) : ∑ k, g (Function.update z i w k) = g w + ∑ k ∈ univ.erase i, g (z k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp only [error, split]
  have := div_le_div_of_nonneg_right (hg x y) (Nat.cast_nonneg (α := ℝ) N)
  rw [sub_div] at this
  rw [add_div, add_div]
  linarith

theorem mean_exp (P0 : ∀ x, 0 ≤ P x) (P1 : ∑ x, P x = 1) {g : X → ℝ} (hg : ∀ x y, g x - g y ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    ∑ x : Fin N → X, draws P x * Real.exp (s * error P g x) ≤ Real.exp (s^2/(8*N)) := by
  have N0 : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h := moment_generating P0 P1 s (error P g (N := N)) (error_change P hg)
  rw [error_mean P1 g hN] at h
  simp only [sub_zero] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp

theorem error_neg (P : X → ℝ) (g : X → ℝ) {N : ℕ} (x : Fin N → X) :
    error P (fun x => - g x) x = - error P g x := by
  simp only [error, Finset.sum_neg_distrib, mul_neg]
  ring

theorem sq_le_exp (y : ℝ) : y^2 ≤ 2 * (Real.exp y + Real.exp (-y) - 2) := by
  wlog h : 0 ≤ y
  · have := this (-y) (by linarith)
    rw [neg_neg, neg_sq] at this
    linarith
  have h1 := Real.quadratic_le_exp_of_nonneg h
  have h2 := Real.add_one_le_exp (-y)
  linarith

theorem second_moment (P0 : ∀ x, 0 ≤ P x) (P1 : ∑ x, P x = 1) {g : X → ℝ}
    (hg : ∀ x y, g x - g y ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ x : Fin N → X, draws P x * (error P g x)^2 ≤ 1/N := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have a := mean_exp P0 P1 hg hN (√N)
  have b := mean_exp P0 P1 hg hN (-√N)
  rw [neg_sq, Real.sq_sqrt N0.le] at b
  rw [Real.sq_sqrt N0.le] at a
  have e : (N:ℝ)/(8*N) = 1/8 := by field_simp
  rw [e] at a b
  have c := Real.exp_bound_div_one_sub_of_interval (x := 1/8) (by norm_num) (by norm_num)
  norm_num at c
  rw [le_div_iff₀ N0]
  calc _ = ∑ x : Fin N → X, draws P x * (√N * error P g x)^2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_pow, Real.sq_sqrt N0.le]; ring
    _ ≤ ∑ x : Fin N → X, draws P x * (2 * (Real.exp (√N * error P g x) + Real.exp (-√N * error P g x) - 2)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (by have := sq_le_exp (√N * error P g x); rwa [← neg_mul] at this) (draws_nonneg P0 x)
    _ = 2 * (∑ x : Fin N → X, draws P x * Real.exp (√N * error P g x) +
          ∑ x : Fin N → X, draws P x * Real.exp (-√N * error P g x) - 2) := by
        simp only [mul_left_comm _ (2:ℝ)]
        rw [← Finset.mul_sum]
        simp only [mul_sub, mul_add]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, draws_total P1, one_mul]
        ring
    _ ≤ 1 := by norm_num at a b ⊢; linarith

theorem first_moment (P0 : ∀ x, 0 ≤ P x) (P1 : ∑ x, P x = 1) {g : X → ℝ}
    (hg : ∀ x y, g x - g y ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ x : Fin N → X, draws P x * |error P g x| ≤ 1/√N := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have r0 : (0:ℝ) < √N := Real.sqrt_pos.mpr N0
  have rr : √(N:ℝ) * √N = N := Real.mul_self_sqrt N0.le
  have pt (y : ℝ) : |y| ≤ (√N * y^2 + 1/√N)/2 := by
    have h := sq_nonneg (√N * |y| - 1)
    rw [← sq_abs y]
    have : (√(N:ℝ) * |y|^2 + 1/√N)/2 - |y| = (√N * |y| - 1)^2 / (2*√N) := by field_simp; ring
    have := div_nonneg h (by positivity : 0 ≤ 2*√(N:ℝ))
    linarith
  have m := mul_le_mul_of_nonneg_left (second_moment P0 P1 hg hN) r0.le
  calc _ ≤ ∑ x : Fin N → X, draws P x * ((√N * (error P g x)^2 + 1/√N)/2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pt _) (draws_nonneg P0 x)
    _ = (√N * ∑ x : Fin N → X, draws P x * (error P g x)^2 + (∑ x : Fin N → X, draws P x) * (1/√N))/2 := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ (√N * (1/N) + 1/√N)/2 := by rw [draws_total P1, one_mul]; linarith
    _ = 1/√N := by
        have : √(N:ℝ) * (1/N) = 1/√N := by
          rw [mul_one_div, div_eq_div_iff N0.ne' r0.ne', one_mul, rr]
        rw [this]; ring

theorem deviation (P0 : ∀ x, 0 ≤ P x) (P1 : ∑ x, P x = 1) {g : X → ℝ}
    (hg : ∀ x y, g x - g y ≤ 1) {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    ∑ x : Fin N → X with a < |error P g x|, draws P x ≤ 2 * Real.exp (-2*N*a^2) := by
  have h1 := tail P0 P1 hN (error P g) (error_change P hg) ha
  have h2 := tail P0 P1 hN (error P fun x => -g x)
    (error_change P fun x y => by have := hg y x; linarith) ha
  rw [error_mean P1 _ hN] at h1 h2
  simp only [zero_add, error_neg] at h1 h2
  rw [two_mul]
  refine le_trans ?_ (add_le_add h1 h2)
  have sub : (univ.filter fun x : Fin N → X => a < |error P g x|) ⊆
      (univ.filter fun x : Fin N → X => a < error P g x) ∪
        (univ.filter fun x : Fin N → X => a < -error P g x) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact lt_abs.mp hx
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun x _ _ => draws_nonneg P0 x).trans ?_
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => draws_nonneg P0 x)

end LostFit
