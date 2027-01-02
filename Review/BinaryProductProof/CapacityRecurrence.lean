module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Polynomial.BigOperators
public import Review.BinaryProductProof.CapacityLists

@[expose] public section

/-! # The least order of a linear recurrence for a sum of powers -/

noncomputable section
namespace SignProjection.Spanning.Tables.Terms

open Finset Polynomial

def powers (T : List (ℕ × ℤ)) (n : ℕ) : ℚ := (T.map fun t => (t.2 : ℚ) * (t.1 : ℚ)^n).sum

theorem powers_eq (T : List (ℕ × ℤ)) (n : ℕ) : powers T n = (pw n T : ℤ) := by
  induction T with
  | nil => simp [powers, pw]
  | cons t T ih =>
    have e : powers (t::T) n = (t.2 : ℚ) * (t.1 : ℚ)^n + powers T n := by simp [powers]
    rw [e, ih, pw]; push_cast; ring

theorem powers_fin (T : List (ℕ × ℤ)) (n : ℕ) :
    powers T n = ∑ s : Fin T.length, ((T.get s).2 : ℚ) * ((T.get s).1 : ℚ)^n := by
  rw [powers, ← List.sum_ofFn]
  congr 1
  conv_lhs => rw [← List.ofFn_get T, List.map_ofFn]
  rfl

def LeastOrder (w : ℕ → ℚ) (k : ℕ) : Prop :=
  (∃ a : Fin k → ℤ, ∀ n, w (n+k) = ∑ i, (a i : ℚ) * w (n+i)) ∧
  ∀ (l : ℕ) (a : Fin l → ℂ) (n₀ : ℕ), (∀ n ≥ n₀, (w (n+l) : ℂ) = ∑ i, a i * (w (n+i) : ℂ)) → k ≤ l

variable {k : ℕ} {x : Fin k → ℕ} {c : Fin k → ℚ} {w : ℕ → ℚ}

theorem exists_order (hw : ∀ n, w n = ∑ s, c s * (x s : ℚ)^n) :
    ∃ a : Fin k → ℤ, ∀ n, w (n+k) = ∑ i, (a i : ℚ) * w (n+i) := by
  let P : ℤ[X] := ∏ s, (X - C (x s : ℤ))
  have monic : P.Monic := monic_prod_of_monic _ _ fun s _ => monic_X_sub_C _
  have degree : P.natDegree = k := by
    rw [natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have root : ∀ s, (x s : ℚ)^k = ∑ i : Fin k, ((-P.coeff i : ℤ) : ℚ) * (x s : ℚ)^(i : ℕ) := by
    intro s
    have z : P.eval (x s : ℤ) = 0 := by
      rw [eval_prod]
      exact prod_eq_zero (mem_univ s) (by simp)
    rw [monic.as_sum, degree, eval_add, eval_finsetSum, ← Fin.sum_univ_eq_sum_range
      (fun i => eval (x s : ℤ) (C (P.coeff i) * X^i))] at z
    simp only [eval_pow, eval_X, eval_mul, eval_C] at z
    have z : ((x s : ℚ))^k + ∑ i : Fin k, (P.coeff i : ℚ) * (x s : ℚ)^(i : ℕ) = 0 := by exact_mod_cast z
    simp only [Int.cast_neg, neg_mul, sum_neg_distrib]
    linear_combination z
  refine ⟨fun i => -P.coeff i, fun n => ?_⟩
  simp only [hw, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [pow_add, root s, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by rw [pow_add]; ring

theorem order_le (hw : ∀ n, w n = ∑ s, c s * (x s : ℚ)^n) (inj : Function.Injective x)
    (hx : ∀ s, x s ≠ 0) (hc : ∀ s, c s ≠ 0) (l : ℕ) (a : Fin l → ℂ) (n₀ : ℕ)
    (h : ∀ n ≥ n₀, (w (n+l) : ℂ) = ∑ i, a i * (w (n+i) : ℂ)) : k ≤ l := by
  let q : Fin k → ℂ := fun s => (x s : ℂ)^l - ∑ i, a i * (x s : ℂ)^(i : ℕ)
  let v : Fin k → ℂ := fun s => c s * (x s : ℂ)^n₀ * q s
  have hw' : ∀ n, (w n : ℂ) = ∑ s, (c s : ℂ) * (x s : ℂ)^n := fun n => by
    rw [hw, Rat.cast_sum]
    exact sum_congr rfl fun s _ => by rw [Rat.cast_mul, ← Nat.cast_pow, Rat.cast_natCast, Nat.cast_pow]
  have zero : v = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun s => (x s : ℂ))
      (fun s t e => inj (Nat.cast_injective e)) fun m => ?_
    have := h (n₀+m) (by omega)
    simp only [hw', mul_sum] at this
    rw [sum_comm, ← sub_eq_zero, ← sum_sub_distrib] at this
    rw [← this]
    refine sum_congr rfl fun s _ => ?_
    simp only [v, q, mul_sub, sub_mul, mul_sum, sum_mul]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  have root : ∀ s, q s = 0 := fun s => by
    have := congrFun zero s
    simp only [v, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', Rat.cast_eq_zero, Nat.cast_eq_zero] at this
    rcases this with (h | h) | h
    · exact (hc s h).elim
    · exact (hx s h.1).elim
    · exact h
  let p : ℂ[X] := ∑ i : Fin l, C (a i) * X^(i : ℕ)
  have small : p.degree < l := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe l)).mpr fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr i.2)
  have monic : (X^l - p).Monic := monic_X_pow_sub small
  have degree : (X^l - p).natDegree = l := by
    refine natDegree_eq_of_degree_eq_some ?_
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  by_contra lt
  refine monic.ne_zero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun s : Fin k => (x s : ℂ)) (fun s t e => inj (Nat.cast_injective e)) (fun s => ?_) ?_)
  · rw [eval_sub, eval_pow, eval_X, eval_finsetSum]
    simpa only [eval_mul, eval_C, eval_pow, eval_X] using root s
  · rw [degree, Fintype.card_fin]; omega

theorem least_order {T : List (ℕ × ℤ)} (distinct : (T.map Prod.fst).Nodup)
    (nonzero : ∀ t ∈ T, t.1 ≠ 0 ∧ t.2 ≠ 0) {D : ℚ} (hD : D ≠ 0) :
    LeastOrder (fun n => powers T n / D) T.length := by
  have hw : ∀ n, powers T n / D =
      ∑ s : Fin T.length, ((T.get s).2 / D : ℚ) * ((T.get s).1 : ℚ)^n := fun n => by
    rw [powers_fin, sum_div]
    exact sum_congr rfl fun s _ => by ring
  refine ⟨exists_order hw, order_le hw (fun s t e => ?_) (fun s => (nonzero _ (T.get_mem s)).1)
    fun s => div_ne_zero (Int.cast_ne_zero.mpr (nonzero _ (T.get_mem s)).2) hD⟩
  have := List.nodup_iff_injective_get.mp distinct
  have g : ∀ s : Fin T.length, (T.map Prod.fst).get (s.cast (by simp)) = (T.get s).1 := by simp
  have := @this (s.cast (by simp)) (t.cast (by simp)) (by rw [g, g]; exact e)
  exact Fin.ext (by simpa using congrArg Fin.val this)

end SignProjection.Spanning.Tables.Terms
