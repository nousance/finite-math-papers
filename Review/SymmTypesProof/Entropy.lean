module

public import Review.SymmTypesProof.Fill
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Multinomial coefficients and entropy -/

noncomputable section
namespace FiniteMath.SymmTypes
open Finset
open scoped Classical

theorem fact_lower (y : ℕ) : y * Real.log y - y ≤ Real.log y.factorial := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp
    · have hy' : (0:ℝ) < y := by exact_mod_cast hy
      have h1 : Real.log (y+1) - Real.log y ≤ 1/y := by
        rw [← Real.log_div (by positivity) hy'.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
        field_simp; ring
      have h2 : y * (Real.log (y+1) - Real.log y) ≤ 1 := by
        calc _ ≤ (y:ℝ) * (1/y) := by gcongr
          _ = 1 := by field_simp
      linarith

theorem fact_upper (y : ℕ) : Real.log y.factorial ≤ y * Real.log y - y + Real.log (y+1) + 1 := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      norm_num; linarith
    · have hy' : (1:ℝ) ≤ y := by exact_mod_cast hy
      have h1 : 2 * (1/(y:ℝ)) / (1/y + 2) ≤ Real.log (y+1) - Real.log y := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have := Real.le_log_one_add_of_nonneg (x := 1/(y:ℝ)) (by positivity)
        rwa [show (1:ℝ) + 1/y = (y+1)/y by field_simp] at this
      have h2 : 2 * (1/((y:ℝ)+1)) / (1/(y+1) + 2) ≤ Real.log (y+1+1) - Real.log (y+1) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have := Real.le_log_one_add_of_nonneg (x := 1/((y:ℝ)+1)) (by positivity)
        rwa [show (1:ℝ) + 1/(y+1) = (y+1+1)/(y+1) by field_simp] at this
      have h3 : (y:ℝ) * (2 * (1/(y:ℝ)) / (1/y + 2)) = 2*y/(2*y+1) := by field_simp; ring
      have h4 : 2 * (1/((y:ℝ)+1)) / (1/(y+1) + 2) = 2/(2*y+3) := by field_simp; ring
      have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ y)
      rw [h3] at h5
      rw [h4] at h2
      have h6 : 1 ≤ 2*(y:ℝ)/(2*y+1) + 2/(2*y+3) := by
        rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith

variable {κ : Type} [Fintype κ]

theorem log_multi (y : κ → ℕ) : Real.log (Nat.multinomial univ y) = Real.log (∑ i, y i).factorial - ∑ i, Real.log (y i).factorial := by
  have h := Nat.multinomial_spec (univ : Finset κ) y
  have h' : (∏ i, ((y i).factorial : ℝ)) * (Nat.multinomial univ y : ℝ) = ((∑ i, y i).factorial : ℕ) := by exact_mod_cast h
  have p : (∏ i, ((y i).factorial : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
  have q : (Nat.multinomial univ y : ℝ) ≠ 0 := by exact_mod_cast (Nat.multinomial_pos univ y).ne'
  rw [← h', Real.log_mul p q, Real.log_prod fun i _ => by positivity]; ring

theorem multi_lower (y : κ → ℕ) : ((∑ i, y i : ℕ):ℝ) * Real.log (∑ i, y i : ℕ) - ∑ i, (y i:ℝ) * Real.log (y i) -
    ∑ i, (Real.log (y i + 1) + 1) ≤ Real.log (Nat.multinomial univ y) := by
  rw [log_multi]
  have h1 := fact_lower (∑ i, y i)
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset κ)) => fact_upper (y i)
  have h3 : ∑ i, ((y i:ℝ) * Real.log (y i) - y i + Real.log (y i + 1) + 1) =
      ∑ i, (y i:ℝ) * Real.log (y i) - ((∑ i, y i : ℕ):ℝ) + ∑ i, (Real.log (y i + 1) + 1) := by
    rw [Nat.cast_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

theorem multi_upper (y : κ → ℕ) : Real.log (Nat.multinomial univ y) ≤
    ((∑ i, y i : ℕ):ℝ) * Real.log (∑ i, y i : ℕ) - ∑ i, (y i:ℝ) * Real.log (y i) + (Real.log ((∑ i, y i : ℕ) + 1) + 1) := by
  rw [log_multi]
  have h1 := fact_upper (∑ i, y i)
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset κ)) => fact_lower (y i)
  rw [sum_sub_distrib, ← Nat.cast_sum] at h2
  linarith

/-- Scaling an allocation of `f` positions by `s` and rounding down keeps the entropy up to logarithms. -/
theorem scaled {x : κ → ℝ} {f s c : ℝ} (x0 : ∀ i, 0 < x i) (hx : ∑ i, x i = f) (s0 : 0 < s) (c0 : 0 < c)
    (hc : ∀ i, c * f ≤ x i) {H : ℝ} (hH : ∀ i, s * x i ≤ H) (hf : 0 < f) :
    s * ∑ i, x i * Real.log (f / x i) - Fintype.card κ * (|Real.log c| + 2 + Real.log (H+1)) ≤
      Real.log (Nat.multinomial univ fun i => ⌊s * x i⌋₊) := by
  refine le_trans ?_ (multi_lower _)
  set y : κ → ℕ := fun i => ⌊s * x i⌋₊
  have y1 : ∀ i, (y i:ℝ) ≤ s * x i := fun i => Nat.floor_le (mul_pos s0 (x0 i)).le
  have y2 : ∀ i, s * x i - 1 ≤ y i := fun i => by have := Nat.lt_floor_add_one (s * x i); simp only [y]; linarith
  set Y : ℝ := ((∑ i, y i : ℕ):ℝ) with hY
  have Y1 : Y ≤ s*f := by rw [hY, Nat.cast_sum, ← hx, mul_sum]; exact sum_le_sum fun i _ => y1 i
  have Y2 : s*f - Fintype.card κ ≤ Y := by
    have := sum_le_sum fun i (_ : i ∈ (univ : Finset κ)) => y2 i
    rw [sum_sub_distrib, ← mul_sum, hx, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
    rw [hY, Nat.cast_sum]; exact this
  have Y0 : 0 ≤ Y := Nat.cast_nonneg _
  have sf : 0 < s*f := mul_pos s0 hf
  have key : Y - s*f ≤ Y * (Real.log Y - Real.log (s*f)) := by
    rcases Y0.eq_or_lt with h | h
    · rw [← h]; simp; exact sf.le
    · have := Real.one_sub_inv_le_log_of_pos (show 0 < Y/(s*f) by positivity)
      rw [Real.log_div h.ne' sf.ne', inv_div] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      calc Y - s*f = Y * (1 - s*f/Y) := by field_simp
        _ ≤ _ := h2
  have term : ∀ i, s * (x i * Real.log (f / x i)) - |Real.log c| ≤ y i * (Real.log (s*f) - Real.log (y i)) := by
    intro i
    have xf : x i ≤ f := by rw [← hx]; exact single_le_sum (fun j _ => (x0 j).le) (mem_univ i)
    have l0 : 0 ≤ Real.log (f / x i) := Real.log_nonneg ((one_le_div (x0 i)).2 xf)
    have l1 : Real.log (f / x i) ≤ |Real.log c| := by
      refine le_trans (Real.log_le_log (div_pos hf (x0 i)) (show f / x i ≤ 1/c from ?_)) ?_
      · rw [div_le_div_iff₀ (x0 i) c0]; linarith [hc i]
      · rw [one_div, Real.log_inv]; exact neg_le_abs _
    have a1 : s * (x i * Real.log (f / x i)) - |Real.log c| ≤ y i * Real.log (f / x i) := by nlinarith [y2 i]
    refine a1.trans ?_
    rcases Nat.eq_zero_or_pos (y i) with h | h
    · rw [h]; simp
    · have h' : (0:ℝ) < y i := by exact_mod_cast h
      refine mul_le_mul_of_nonneg_left ?_ h'.le
      rw [← Real.log_div sf.ne' h'.ne']
      refine Real.log_le_log (div_pos hf (x0 i)) ?_
      rw [div_le_div_iff₀ (x0 i) h']
      nlinarith [y1 i]
  have small : ∀ i, Real.log (y i + 1) + 1 ≤ Real.log (H+1) + 1 := fun i => by
    gcongr; exact (y1 i).trans (hH i)
  have s1 := sum_le_sum fun i (_ : i ∈ (univ : Finset κ)) => term i
  have s2 := sum_le_sum fun i (_ : i ∈ (univ : Finset κ)) => small i
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at s1
  rw [sum_const, card_univ, nsmul_eq_mul] at s2
  have e : ∑ i, (y i:ℝ) * (Real.log (s*f) - Real.log (y i)) = Y * Real.log (s*f) - ∑ i, (y i:ℝ) * Real.log (y i) := by
    rw [hY, Nat.cast_sum, sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e] at s1
  have k0 : (0:ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  nlinarith

end FiniteMath.SymmTypes
