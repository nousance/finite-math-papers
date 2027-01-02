module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # One factorial: k^h k!/(k+h)! against exp(-h^2/(2k)) -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace DiagonalWide
open Finset Filter Topology
open scoped Nat

/-- log((k+a)!/k!) - a log k. -/
theorem up_eq {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : Real.log ((k + a)! : ℕ) - Real.log (k ! : ℕ) - a * Real.log k = ∑ i ∈ range a, Real.log (1 + ((i : ℝ) + 1) / k) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ← ih, ← add_assoc, Nat.factorial_succ]
    push_cast
    have f0 : ((k + a)! : ℝ) ≠ 0 := by positivity
    have e : 1 + ((a : ℝ) + 1) / k = (k + a + 1) / k := by field_simp; ring
    rw [Real.log_mul (by positivity) f0, e, Real.log_div (by positivity) k0.ne']; ring

/-- a log k - log(k!/(k-a)!). -/
theorem down_eq {k : ℕ} (hk : 1 ≤ k) (a : ℕ) (ha : a ≤ k) :
    Real.log ((k - a)! : ℕ) - Real.log (k ! : ℕ) + a * Real.log k = ∑ i ∈ range a, -Real.log (1 - (i : ℝ) / k) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  induction a with
  | zero => simp
  | succ a ih =>
    have ih := ih (by omega)
    rw [sum_range_succ, ← ih]
    have e0 : k - a = (k - (a + 1)) + 1 := by omega
    have c : ((k - (a + 1) : ℕ) : ℝ) = k - a - 1 := by rw [Nat.cast_sub ha]; push_cast; ring
    have p : (0 : ℝ) < k - a := by have : ((a + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast ha
                                   push_cast at this; linarith
    have f0 : ((k - (a + 1))! : ℝ) ≠ 0 := by positivity
    rw [e0, Nat.factorial_succ]; push_cast
    rw [c, show (k : ℝ) - a - 1 + 1 = k - a by ring, Real.log_mul p.ne' f0,
      show 1 - (a : ℝ) / k = (k - a) / k by field_simp, Real.log_div p.ne' k0.ne']
    ring

theorem gauss_sum (a : ℕ) : ∑ i ∈ range a, ((i : ℝ) + 1 / 2) = a ^ 2 / 2 := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih]; push_cast; ring

/-- log x - log y ≥ (x - y)/n for y ≤ x ≤ n. -/
theorem log_step {x y n : ℝ} (hy : 0 < y) (hx : y ≤ x) (hn : x ≤ n) : (x - y) / n ≤ Real.log x - Real.log y := by
  have x0 : 0 < x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos x0 hy)
  rw [Real.log_div x0.ne' hy.ne', inv_div] at h
  refine le_trans ?_ h
  rw [show 1 - y / x = (x - y) / x by field_simp]
  have : 0 ≤ x - y := by linarith
  gcongr

/-- Discrete convexity above. -/
theorem up_low {k n : ℕ} (hk : 1 ≤ k) (a : ℕ) (ha : k + a ≤ n) :
    (a : ℝ) ^ 2 / (2 * n) + a / (2 * n) ≤ Real.log ((k + a)! : ℕ) - Real.log (k ! : ℕ) - a * Real.log k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [up_eq hk]
  have s : ∑ i ∈ range a, (((i : ℝ) + 1 / 2) / n + 1 / (2 * n)) = (a : ℝ) ^ 2 / (2 * n) + a / (2 * n) := by
    rw [sum_add_distrib, ← sum_div, gauss_sum]; simp; ring
  rw [← s]
  refine sum_le_sum fun i hi => ?_
  have hi : i + 1 ≤ a := mem_range.mp hi
  have b : (k : ℝ) + (i + 1) ≤ n := by exact_mod_cast (by omega : k + (i + 1) ≤ n)
  have := log_step k0 (by linarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i] : (k : ℝ) ≤ k + (i + 1)) b
  rw [show 1 + ((i : ℝ) + 1) / k = (k + (i + 1)) / k by field_simp, Real.log_div (by positivity) k0.ne']
  refine le_trans (le_of_eq ?_) this
  field_simp; ring

/-- Discrete convexity below. -/
theorem down_low {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (a : ℕ) (ha : a ≤ k) :
    (a : ℝ) ^ 2 / (2 * n) - a / (2 * n) ≤ Real.log ((k - a)! : ℕ) - Real.log (k ! : ℕ) + a * Real.log k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [down_eq hk a ha]
  have s : ∑ i ∈ range a, (((i : ℝ) + 1 / 2) / n - 1 / (2 * n)) = (a : ℝ) ^ 2 / (2 * n) - a / (2 * n) := by
    rw [sum_sub_distrib, ← sum_div, gauss_sum]; simp; ring
  rw [← s]
  refine sum_le_sum fun i hi => ?_
  have hi : i + 1 ≤ a := mem_range.mp hi
  have p : (0 : ℝ) < k - i := by have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hi.trans ha
                                 push_cast at this; linarith
  have b : (k : ℝ) ≤ n := by exact_mod_cast hn
  have := log_step p (by linarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i] : (k : ℝ) - i ≤ k) b
  rw [show 1 - (i : ℝ) / k = (k - i) / k by field_simp, Real.log_div p.ne' k0.ne']
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
  field_simp; ring

/-- The normalized reciprocal factorial at k + h. -/
def wt1 (k : ℕ) (h : ℤ) : ℝ := if 0 ≤ (k : ℤ) + h then (k ! : ℝ) * (k : ℝ) ^ h / (((k : ℤ) + h).toNat)! else 0

theorem wt1_nonneg (k : ℕ) (h : ℤ) : 0 ≤ wt1 k h := by unfold wt1; split_ifs <;> positivity

theorem wt1_up {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : wt1 k a = Real.exp (-(Real.log ((k + a)! : ℕ) - Real.log (k ! : ℕ) - a * Real.log k)) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [wt1, if_pos (by positivity), show ((k : ℤ) + a).toNat = k + a by omega, zpow_natCast]
  have f1 : (0 : ℝ) < ((k + a)! : ℕ) := by positivity
  have f2 : (0 : ℝ) < (k ! : ℕ) := by positivity
  rw [show -(Real.log ((k + a)! : ℕ) - Real.log (k ! : ℕ) - a * Real.log k) = Real.log (k ! : ℕ) + a * Real.log k - Real.log ((k + a)! : ℕ) by ring,
    Real.exp_sub, Real.exp_add, Real.exp_log f1, Real.exp_log f2, ← Real.log_pow, Real.exp_log (by positivity)]

theorem wt1_down {k : ℕ} (hk : 1 ≤ k) (a : ℕ) (ha : a ≤ k) :
    wt1 k (-a) = Real.exp (-(Real.log ((k - a)! : ℕ) - Real.log (k ! : ℕ) + a * Real.log k)) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [wt1, if_pos (by omega), show ((k : ℤ) + -a).toNat = k - a by omega, zpow_neg, zpow_natCast]
  have f1 : (0 : ℝ) < ((k - a)! : ℕ) := by positivity
  have f2 : (0 : ℝ) < (k ! : ℕ) := by positivity
  rw [show -(Real.log ((k - a)! : ℕ) - Real.log (k ! : ℕ) + a * Real.log k) = Real.log (k ! : ℕ) - a * Real.log k - Real.log ((k - a)! : ℕ) by ring,
    Real.exp_sub, Real.exp_sub, Real.exp_log f1, Real.exp_log f2, ← Real.log_pow, Real.exp_log (by positivity)]
  rfl

/-- Gaussian domination for one count between 0 and n: the linear terms cancel over a vector of sum zero. -/
theorem wt1_le {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (h : ℤ) (hh : (k : ℤ) + h ≤ n) :
    wt1 k h ≤ Real.exp (-((h : ℝ) ^ 2 / (2 * n)) - h / (2 * n)) := by
  rcases le_total 0 h with h0 | h0
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [wt1_up hk]
    have := up_low hk a (n := n) (by omega)
    apply Real.exp_le_exp.mpr; push_cast; linarith
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h0)
    obtain rfl : h = -a := by omega
    by_cases q : a ≤ k
    · rw [wt1_down hk a q]
      have := down_low hk hn a q
      apply Real.exp_le_exp.mpr; push_cast
      have e : ((-(a : ℝ)) ^ 2) = a ^ 2 := by ring
      rw [e, neg_div]; linarith
    · rw [wt1, if_neg (by omega)]; positivity

/-- The local limit for one count, with an explicit error. -/
theorem wt1_near {k : ℕ} (hk : 1 ≤ k) (h : ℤ) (hh : 2 * |(h : ℝ)| ≤ k) :
    ∃ θ : ℝ, wt1 k h = Real.exp (-((h : ℝ) ^ 2 / (2 * k)) + θ) ∧ |θ| ≤ |(h : ℝ)| / k + |(h : ℝ)| ^ 3 * 2 / k ^ 2 := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have lg : ∀ x : ℝ, |x| ≤ 1 / 2 → |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
    intro x hx
    obtain ⟨x1, x2⟩ := abs_le.mp hx
    have p : 0 < 1 + x := by linarith
    have a := Real.log_le_sub_one_of_pos p
    have b := Real.one_sub_inv_le_log_of_pos p
    have c : 1 - (1 + x)⁻¹ = x - x ^ 2 / (1 + x) := by field_simp; ring
    have d : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by rw [div_le_iff₀ p]; nlinarith [sq_nonneg x]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have sm : ∀ (a : ℕ) (f : ℕ → ℝ), 2 * (a : ℝ) ≤ k → (∀ i < a, |f i| ≤ a / k) → |∑ i ∈ range a, (Real.log (1 + f i) - f i)| ≤ (a : ℝ) ^ 3 * 2 / k ^ 2 := by
    intro a f ha hf
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ range a, |Real.log (1 + f i) - f i| ≤ 2 * ((a : ℝ) / k) ^ 2 := by
      intro i hi
      have h1 := hf i (mem_range.mp hi)
      refine (lg _ (h1.trans (by rw [div_le_div_iff₀ k0 (by norm_num)]; linarith))).trans ?_
      rw [← sq_abs (f i)]; gcongr
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  rcases le_total 0 h with h0 | h0
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.abs_cast] at hh ⊢
    have S := sm a (fun i => ((i : ℝ) + 1) / k) hh fun i hi => by
      rw [abs_of_nonneg (by positivity)]; gcongr; exact_mod_cast hi
    have L : ∑ i ∈ range a, ((i : ℝ) + 1) / k = a ^ 2 / (2 * k) + a / (2 * k) := by
      have : ∀ i : ℕ, ((i : ℝ) + 1) / k = ((i : ℝ) + 1 / 2) / k + 1 / (2 * k) := fun i => by field_simp; ring
      simp only [this]; rw [sum_add_distrib, ← sum_div, gauss_sum]; simp; ring
    rw [sum_sub_distrib, L] at S
    refine ⟨-(∑ i ∈ range a, Real.log (1 + ((i : ℝ) + 1) / k) - (a : ℝ) ^ 2 / (2 * k)), ?_, ?_⟩
    · rw [wt1_up hk, up_eq hk]; congr 1; ring
    · rw [abs_neg]
      have z : 0 ≤ (a : ℝ) / (2 * k) := by positivity
      have z2 : (a : ℝ) / k = 2 * (a / (2 * k)) := by field_simp
      obtain ⟨s1, s2⟩ := abs_le.mp S
      rw [abs_le]; constructor <;> linarith
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h0)
    obtain rfl : h = -a := by omega
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast, neg_sq] at hh ⊢
    have ak : a ≤ k := by have : (a : ℝ) ≤ k := by linarith [show (0 : ℝ) ≤ a from Nat.cast_nonneg a]
                          exact_mod_cast this
    have S := sm a (fun i => -((i : ℝ) / k)) hh fun i hi => by
      rw [abs_neg, abs_of_nonneg (by positivity)]; gcongr
    have L : ∑ i ∈ range a, -((i : ℝ) / k) = -(a ^ 2 / (2 * k)) + a / (2 * k) := by
      have : ∀ i : ℕ, -((i : ℝ) / k) = -(((i : ℝ) + 1 / 2) / k) + 1 / (2 * k) := fun i => by field_simp; ring
      simp only [this]; rw [sum_add_distrib, sum_neg_distrib, ← sum_div, gauss_sum]; simp; ring
    rw [sum_sub_distrib, L] at S
    simp only [← sub_eq_add_neg] at S
    refine ⟨∑ i ∈ range a, Real.log (1 - (i : ℝ) / k) + (a : ℝ) ^ 2 / (2 * k), ?_, ?_⟩
    · rw [wt1_down hk a ak, down_eq hk a ak, sum_neg_distrib]; congr 1; ring
    · have z : 0 ≤ (a : ℝ) / (2 * k) := by positivity
      have z2 : (a : ℝ) / k = 2 * (a / (2 * k)) := by field_simp
      obtain ⟨s1, s2⟩ := abs_le.mp S
      rw [abs_le]; constructor <;> linarith

end DiagonalWide
