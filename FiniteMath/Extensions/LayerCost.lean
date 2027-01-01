module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
A finite layer inequality for growing symmetric corank.

Work at one prime. Heights are indexed from zero. Each step removes
one collection of cells and then another, with the second dominating
the first on every prefix. The group theory giving this domination
and the surrounding probability bounds are separate arguments.
-/

namespace LayerCost

open Finset

/-- Twice the number of unordered pairs in a layer. -/
def energy (k : ℤ) : ℤ := k * (k - 1)

def tail (k : ℤ) (j : ℕ) : ℤ := max (k - j) 0

/-- Summation by parts, retaining the contribution at the last height. -/
private theorem parts (m : ℕ) (k v : ℕ → ℤ)
    (dec : ∀ e, e < m → k (e + 1) ≤ k e)
    (pref : ∀ t, t ≤ m → 0 ≤ ∑ e ∈ range t, v e) :
    k m * (∑ e ∈ range m, v e) ≤ ∑ e ∈ range m, k e * v e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have earlier := ih (fun e he => dec e (by omega)) (fun t ht => pref t (by omega))
    have a := mul_le_mul_of_nonneg_right (dec m (by omega)) (pref (m+1) le_rfl)
    rw [sum_range_succ] at a
    rw [sum_range_succ, sum_range_succ]
    linarith only [earlier, a]

theorem prefix_cost (m : ℕ) (k x y : ℕ → ℤ)
    (nonneg : 0 ≤ k m) (dec : ∀ e, e < m → k (e + 1) ≤ k e)
    (pref : ∀ t, t ≤ m → (∑ e ∈ range t, x e) ≤ ∑ e ∈ range t, y e) :
    (∑ e ∈ range m, k e * x e) ≤ ∑ e ∈ range m, k e * y e := by
  have pos (t : ℕ) (ht : t ≤ m) : 0 ≤ ∑ e ∈ range t, (y e - x e) := by
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (pref t ht)
  have h := le_trans (mul_nonneg nonneg (pos m le_rfl)) (parts m k (fun e => y e - x e) dec pos)
  simp only [mul_sub, sum_sub_distrib] at h
  exact sub_nonneg.mp h

theorem local_cost (k x y : ℤ) (h : 0 ≤ x+y) (ht : x+y ≤ 2) :
    4 * (k*x) ≤ energy k - energy (k-x-y) + 3 * (x+y) + 2 * (k*x - k*y) := by
  have t := mul_nonneg h (sub_nonneg.mpr ht)
  unfold energy
  linarith only [t]

theorem one_step (m : ℕ) (k k' x y : ℕ → ℤ)
    (nonneg : 0 ≤ k m) (dec : ∀ e, e < m → k (e + 1) ≤ k e)
    (pref : ∀ t, t ≤ m → (∑ e ∈ range t, x e) ≤ ∑ e ∈ range t, y e)
    (step : ∀ e, e < m → k' e = k e - x e - y e)
    (size : ∀ e, e < m → 0 ≤ x e + y e ∧ x e + y e ≤ 2) :
    4 * (∑ e ∈ range m, k e * x e) ≤
      ∑ e ∈ range m, (energy (k e) - energy (k' e) + 3 * (k e - k' e)) := by
  have h := prefix_cost m k x y nonneg dec pref
  have raw : (∑ e ∈ range m, 4 * (k e * x e)) ≤
      ∑ e ∈ range m, ((energy (k e) - energy (k' e) + 3 * (k e - k' e)) +
        2 * (k e * x e - k e * y e)) := by
    refine sum_le_sum ?_
    intro e he
    have lt := mem_range.mp he
    rw [step e lt, show k e - (k e - x e - y e) = x e + y e by ring]
    exact local_cost _ _ _ (size e lt).1 (size e lt).2
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib] at raw
  linarith only [h, raw]

private theorem strip (k : ℤ) (n : ℕ) (hk : 0 ≤ k) :
    energy k - energy (tail k n) = 2 * ∑ i ∈ range n, tail k (i+1) := by
  induction n with
  | zero => simp [tail, max_eq_left hk]
  | succ n ih =>
    rw [sum_range_succ]
    have e : energy (tail k n) - energy (tail k (n+1)) = 2 * tail k (n+1) := by
      unfold tail
      push_cast
      by_cases h : k ≤ n
      · rw [max_eq_right (by omega : k - n ≤ 0), max_eq_right (by omega : k - (n+1 : ℤ) ≤ 0)]
        simp
      · rw [max_eq_left (by omega : 0 ≤ k - n), max_eq_left (by omega : 0 ≤ k - (n+1 : ℤ))]
        unfold energy
        ring
    linarith only [ih, e]

private theorem slide (k : ℤ) (n : ℕ) :
    (∑ i ∈ range n, tail k (i+1)) + tail k (n+1) =
    tail k 1 + ∑ i ∈ range n, tail k (i+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, add_assoc]

theorem bounded_loss (k z : ℤ) (n : ℕ)
    (hz : 0 ≤ z) (hz' : z ≤ k) (hlen : k - z ≤ n) :
    energy k - energy z + 3 * (k - z) ≤
       2 * (∑ i ∈ range n, tail k (i+2)) + 5 * k := by
  have hk := hz.trans hz'
  have a := strip k n hk
  have b := slide k n
  have c : 0 ≤ tail k (n+1) := le_max_right _ _
  have f : tail k 1 ≤ k := by unfold tail; omega
  have cut : tail k n ≤ z := by unfold tail; omega
  have t : energy (tail k n) ≤ energy z := by
    rcases cut.eq_or_lt with h | h
    · rw [h]
    · have p : 0 ≤ tail k n := le_max_right _ _
      have l := mul_nonneg (sub_nonneg.mpr cut) (by omega : 0 ≤ z + tail k n - 1)
      unfold energy
      linarith only [l]
  linarith only [a, b, c, f, t, hz]

/-- The numerical part of (C3). A column removes at most two cells in
each layer. The cost uses the heights before the column is processed.
Only 2d consecutive tails of the initial heights enter the upper bound. -/
theorem whole_list (m d : ℕ) (k x y : ℕ → ℕ → ℤ)
    (nonneg : ∀ i, i ≤ d → ∀ e, e ≤ m → 0 ≤ k i e)
    (dec : ∀ i, i < d → ∀ e, e < m → k i (e+1) ≤ k i e)
    (pref : ∀ i, i < d → ∀ t, t ≤ m →
      (∑ e ∈ range t, x i e) ≤ ∑ e ∈ range t, y i e)
    (step : ∀ i, i < d → ∀ e, e < m →
      k (i+1) e = k i e - x i e - y i e)
    (size : ∀ i, i < d → ∀ e, e < m →
      0 ≤ x i e + y i e ∧ x i e + y i e ≤ 2) :
    4 * (∑ i ∈ range d, ∑ e ∈ range m, k i e * x i e) ≤
      2 * (∑ j ∈ range (2*d), ∑ e ∈ range m, tail (k 0 e) (j+2)) +
      5 * (∑ e ∈ range m, k 0 e) := by
  let P := fun i e => energy (k i e) + 3 * k i e
  have h : (∑ i ∈ range d, 4 * ∑ e ∈ range m, k i e * x i e) ≤
      ∑ i ∈ range d, ∑ e ∈ range m, (P i e - P (i+1) e) := by
    refine sum_le_sum ?_
    intro i hi
    have lt := mem_range.mp hi
    have a := one_step m (k i) (k (i+1)) (x i) (y i)
      (nonneg i lt.le m le_rfl) (dec i lt) (pref i lt) (step i lt) (size i lt)
    refine le_trans a ?_
    refine le_of_eq (sum_congr rfl ?_)
    intro e _
    dsimp [P]
    ring
  rw [← mul_sum, sum_comm (s := range d) (t := range m)
    (f := fun i e => P i e - P (i+1) e)] at h
  refine h.trans ?_
  rw [sum_comm (s := range (2*d)) (t := range m), mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro e he
  have lt := mem_range.mp he
  have bd (i : ℕ) (hi : i ≤ d) : 0 ≤ k 0 e - k i e ∧ k 0 e - k i e ≤ 2 * (i : ℤ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have s := size i hi e lt
      rw [step i hi e lt]
      omega
  have b := bd d le_rfl
  have a := bounded_loss (k 0 e) (k d e) (2*d) (nonneg d le_rfl e lt.le)
    (by omega) (by omega)
  rw [sum_range_sub' (fun i => P i e)]
  dsimp [P]
  linarith only [a]

end LayerCost
