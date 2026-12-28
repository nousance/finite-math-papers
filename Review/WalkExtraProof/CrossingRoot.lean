module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

/-! # The root of 32p(1 − 4p + 6p²)² = 1 -/

noncomputable section
namespace FiniteMath.WalkExtra

open Set

def balance (p : ℝ) : ℝ := 32 * p * (1 - 4*p + 6*p^2)^2

theorem balance_deriv (x : ℝ) :
    HasDerivAt balance (32 * (1 - 4*x + 6*x^2) * (1 - 12*x + 30*x^2)) x := by
  have h1 : HasDerivAt (fun p : ℝ => 1 - 4*p + 6*p^2) (0 - 4*1 + 6*(2*x)) x :=
    ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 4)).add
      (((hasDerivAt_pow 2 x).congr_deriv (by simp)).const_mul 6)
  have h2 := ((hasDerivAt_id x).const_mul 32).mul (h1.pow 2)
  refine h2.congr_deriv ?_
  simp
  ring

def turn : ℝ := (6 - √6)/30

theorem turn_bounds : 0.118 < turn ∧ turn < 0.119 := by
  have h1 : √6 < 2.45 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : 2.44 < √6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold turn
  constructor <;> linarith

theorem quad_eq (x : ℝ) : 1 - 12*x + 30*x^2 = 30*(x - turn)*(x - (6 + √6)/30) := by
  have h : √6^2 = 6 := Real.sq_sqrt (by norm_num)
  unfold turn
  linear_combination (1/30) * h

theorem quad_pos {x : ℝ} (h : x < turn) : 0 < 1 - 12*x + 30*x^2 := by
  have h2 : (0:ℝ) ≤ √6 := Real.sqrt_nonneg 6
  have h3 : x < (6 + √6)/30 := h.trans_le (by unfold turn; linarith)
  rw [quad_eq]
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h3)]

theorem quad_neg {x : ℝ} (h : turn < x) (h' : x ≤ 1/4) : 1 - 12*x + 30*x^2 < 0 := by
  have h2 : 2.44 < √6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h3 : x < (6 + √6)/30 := by linarith
  rw [quad_eq]
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr h3)]

private theorem mass_pos (x : ℝ) : 0 < 1 - 4*x + 6*x^2 := by nlinarith [sq_nonneg (3*x-1)]

theorem balance_continuous : Continuous balance := by unfold balance; fun_prop

theorem balance_mono : StrictMonoOn balance (Icc 0 turn) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) balance_continuous.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(balance_deriv x).deriv]
  have := mass_pos x
  have := quad_pos hx.2
  positivity

theorem balance_anti : StrictAntiOn balance (Icc turn (1/4)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) balance_continuous.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(balance_deriv x).deriv]
  have h1 := mass_pos x
  have h2 := quad_neg hx.1 hx.2.le
  exact mul_neg_of_pos_of_neg (by positivity) h2

theorem balance_end : balance (1/4) = 9/8 := by unfold balance; norm_num

/-- On the falling part the value stays above one. -/
theorem balance_falling {x : ℝ} (h : turn ≤ x) (h' : x ≤ 1/4) : 1 < balance x := by
  have hb := turn_bounds
  have h1 := balance_anti.antitoneOn ⟨h, h'⟩ ⟨by linarith, le_rfl⟩ h'
  rw [balance_end] at h1
  linarith

theorem root_mem {c : ℝ} (hc' : c ≤ 1/4) (root : balance c = 1) : c < turn := by
  by_contra h
  exact (balance_falling (not_lt.mp h) hc').ne' root

/-- Below the root the value is below one and past the root it is above one. -/
theorem balance_sign {c x : ℝ} (hc : 0 < c) (hc' : c ≤ 1/4) (root : balance c = 1)
    (hx : 0 < x) (hx' : x ≤ 1/4) : 1 < balance x ↔ c < x := by
  have ht := root_mem hc' root
  rcases lt_or_ge x turn with h | h
  · rw [← root]
    exact balance_mono.lt_iff_lt ⟨hc.le, ht.le⟩ ⟨hx.le, h.le⟩
  · exact iff_of_true (balance_falling h hx') (ht.trans_le h)

theorem root_exists : ∃ c : ℝ, 0.0452051209056 < c ∧ c < 0.0452051209057 ∧ balance c = 1 := by
  have h := intermediate_value_Ioo (a := (0.0452051209056:ℝ)) (b := 0.0452051209057)
    (by norm_num) balance_continuous.continuousOn
  have hm : (1:ℝ) ∈ Ioo (balance 0.0452051209056) (balance 0.0452051209057) := by
    unfold balance; constructor <;> norm_num
  obtain ⟨c, hc, he⟩ := h hm
  exact ⟨c, hc.1, hc.2, he⟩

theorem root_unique {c x : ℝ} (hc : 0 < c) (hc' : c ≤ 1/4) (root : balance c = 1)
    (hx : 0 < x) (hx' : x ≤ 1/4) (rx : balance x = 1) : x = c := by
  refine le_antisymm ?_ ?_
  · exact not_lt.mp fun h => ((balance_sign hc hc' root hx hx').mpr h).ne' rx
  · exact not_lt.mp fun h => ((balance_sign hx hx' rx hc hc').mpr h).ne' root

/-- Which of the two values is larger. -/
theorem overtakes (p : ℝ) :
    1 / (2 * (1 - 4*p + 6*p^2)) < √(8*p) ↔ 1 < balance p := by
  have h := mass_pos p
  rw [Real.lt_sqrt (by positivity), div_pow, one_pow, div_lt_iff₀ (by positivity)]
  unfold balance
  constructor <;> intro h' <;> nlinarith

end FiniteMath.WalkExtra
