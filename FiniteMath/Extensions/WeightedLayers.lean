module

public import FiniteMath.Extensions.LayerPath
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
Weighted intervals in the growing-corank argument.

Take the common refinement of the finitely many singular-value breakpoints
in one embedding. Each cell has a real length and integer heights. The
prefix error is uniform in the endpoint. The bounds below show how it
propagates through a list of compatible columns and a nonsingular border,
respectively. No estimate on the singular values themselves is assumed
except for the stated height and prefix hypotheses.
-/

namespace WeightedLayers

open Finset LayerCost

/-- An initial uniform error is multiplied by the first height. -/
theorem prefix_error (m : ℕ) (k v : ℕ → ℝ) (err : ℝ)
    (dec : ∀ e, e < m → k (e+1) ≤ k e)
    (pref : ∀ t, t ≤ m → 0 ≤ err + ∑ e ∈ range t, v e) :
    k m * (err + ∑ e ∈ range m, v e) ≤
      k 0 * err + ∑ e ∈ range m, k e * v e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := ih (fun e he => dec e (by omega)) (fun t ht => pref t (by omega))
    have b := mul_le_mul_of_nonneg_right (dec m (by omega)) (pref (m+1) le_rfl)
    rw [sum_range_succ] at b
    rw [sum_range_succ, sum_range_succ]
    linarith only [a, b]

def potential (k : ℤ) : ℝ := ((energy k + 3 * k : ℤ) : ℝ)

theorem step (m : ℕ) (w : ℕ → ℝ) (k k' x y : ℕ → ℤ) (err : ℝ)
    (width : ∀ e, e < m → 0 ≤ w e)
    (nonneg : 0 ≤ k m) (dec : ∀ e, e < m → k (e+1) ≤ k e)
    (pref : ∀ t, t ≤ m → 0 ≤ err + ∑ e ∈ range t, w e * ((y e : ℝ) - x e))
    (move : ∀ e, e < m → k' e = k e - x e - y e)
    (size : ∀ e, e < m → 0 ≤ x e + y e ∧ x e + y e ≤ 2) :
    4 * (∑ e ∈ range m, w e * k e * x e) ≤
      (∑ e ∈ range m, w e * (potential (k e) - potential (k' e))) +
        2 * k 0 * err := by
  have s := prefix_error m (fun e => k e) (fun e => w e * ((y e : ℝ) - x e)) err
    (fun e he => by exact_mod_cast dec e he) pref
  have p := (mul_nonneg (by exact_mod_cast nonneg : 0 ≤ (k m : ℝ)) (pref m le_rfl)).trans s
  have raw : (∑ e ∈ range m, 4 * (w e * k e * x e)) ≤
      ∑ e ∈ range m, (w e * (potential (k e) - potential (k' e)) -
        2 * ((k e : ℝ) * (w e * ((y e : ℝ) - x e)))) := by
    apply sum_le_sum
    intro e he
    have lt := mem_range.mp he
    have a : (4 * (k e * x e) : ℤ) ≤
        energy (k e) - energy (k' e) + 3 * (k e - k' e) +
        2 * (k e * x e - k e * y e) := by
      rw [move e lt, show k e - (k e - x e - y e) = x e + y e by ring]
      exact local_cost _ _ _ (size e lt).1 (size e lt).2
    have b := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.mpr a) (width e lt)
    unfold potential
    push_cast at b ⊢
    linarith only [b]
  rw [← mul_sum, sum_sub_distrib, ← mul_sum] at raw
  linarith only [p, raw]

/-- Cost of a whole list, with weights (interval lengths) and one error
per column. The first height at that step absorbs its prefix error. -/
theorem list_bound (m d : ℕ) (w err : ℕ → ℝ) (k x y : ℕ → ℕ → ℤ)
    (width : ∀ e, e < m → 0 ≤ w e)
    (nonneg : ∀ i, i ≤ d → ∀ e, e ≤ m → 0 ≤ k i e)
    (dec : ∀ i, i < d → ∀ e, e < m → k i (e+1) ≤ k i e)
    (pref : ∀ i, i < d → ∀ t, t ≤ m →
      0 ≤ err i + ∑ e ∈ range t, w e * ((y i e : ℝ) - x i e))
    (move : ∀ i, i < d → ∀ e, e < m →
      k (i+1) e = k i e - x i e - y i e)
    (size : ∀ i, i < d → ∀ e, e < m →
      0 ≤ x i e + y i e ∧ x i e + y i e ≤ 2) :
    4 * (∑ i ∈ range d, ∑ e ∈ range m, w e * k i e * x i e) ≤
      2 * (∑ j ∈ range (2*d), ∑ e ∈ range m, w e * tail (k 0 e) (j+2)) +
      5 * (∑ e ∈ range m, w e * k 0 e) +
      2 * (∑ i ∈ range d, (k i 0 : ℝ) * err i) := by
  have raw := sum_le_sum (s := range d) (fun i hi =>
    step m w (k i) (k (i+1)) (x i) (y i) (err i) width
      (nonneg i (mem_range.mp hi).le m le_rfl) (dec i (mem_range.mp hi))
      (pref i (mem_range.mp hi)) (move i (mem_range.mp hi)) (size i (mem_range.mp hi)))
  rw [← mul_sum, sum_add_distrib] at raw
  refine raw.trans (add_le_add ?_ ?_)
  case refine_2 =>
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl (fun _ _ => mul_assoc ..))
  rw [sum_comm (s := range d), sum_comm (s := range (2*d)), mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro e he
  have lt := mem_range.mp he
  have bd : ∀ i, i ≤ d → k i e ≤ k 0 e ∧ k 0 e - k i e ≤ 2 * (i : ℤ) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have s := size i hi e lt
      rw [move i hi e lt]
      omega
  have b := bd d le_rfl
  have a := bounded_loss (k 0 e) (k d e) (2*d) (nonneg d le_rfl e lt.le)
    b.1 (by omega)
  have q := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.mpr a) (width e lt)
  rw [← mul_sum, sum_range_sub' (fun i => potential (k i e)), ← mul_sum]
  unfold potential
  push_cast at q ⊢
  linarith only [q]

open LayerPath

private theorem positive (m j : ℕ) (w : ℕ → ℝ) (B : ℕ → ℤ) (dec : Antitone B) :
    ∃ t ≤ m, (∀ e, e < t → (j : ℤ) < B e) ∧
      (∑ e ∈ range m, w e * tail (B e) j) =
        ∑ e ∈ range t, w e * ((B e : ℝ) - j) := by
  induction m with
  | zero => exact ⟨0,le_rfl,by simp,by simp⟩
  | succ m ih =>
    by_cases h : (j : ℤ) < B m
    · have p (e : ℕ) (he : e < m+1) : (j : ℤ) < B e := h.trans_le (dec (by omega))
      refine ⟨m+1,le_rfl,p,sum_congr rfl ?_⟩
      intro e he
      unfold tail
      rw [max_eq_left (sub_nonneg.mpr (p e (mem_range.mp he)).le)]
      push_cast
      rfl
    obtain ⟨t,ht,q,eq⟩ := ih
    refine ⟨t,by omega,q,?_⟩
    rw [sum_range_succ, eq, show tail (B m) j = 0 from max_eq_right (by omega)]
    simp

/-- A single tail moves by the width of the enlargement. -/
theorem level (m h j : ℕ) (w : ℕ → ℝ) (err : ℝ) (C B : ℕ → ℤ)
    (k x : ℕ → ℕ → ℤ) (width : ∀ e, e < m → 0 ≤ w e) (dec : Antitone B)
    (drop : ∀ i e, i < h → e < m → 0 ≤ x i e ∧ x i e ≤ 1)
    (interlace : ∀ i e, i < h → e < m → B e ≤ k i e + h)
    (bound : ∀ t, t ≤ m →
       (∑ e ∈ range t, w e * B e) ≤ (∑ e ∈ range t, w e * C e) +
         h * (∑ e ∈ range t, w e) -
         2 * (∑ i ∈ range h, ∑ e ∈ range t, w e * x i e) + err) :
    (∑ e ∈ range m, w e * tail (B e) j) ≤
      (∑ e ∈ range m, w e * tail (C e) (j+h)) +
      2 * (∑ i ∈ range h, ∑ e ∈ range m, w e * mark (k i e) (x i e) h j) + err := by
  obtain ⟨t,ht,p,eq⟩ := positive m j w B dec
  rw [eq]
  have g : (∑ e ∈ range t, w e * ((C e : ℝ) - ((j+h : ℕ) : ℝ))) ≤
      ∑ e ∈ range m, w e * tail (C e) (j+h) := by
    refine (sum_le_sum (s := range t) (g := fun e => w e * tail (C e) (j+h)) ?_).trans ?_
    · intro e he
      have a : C e - ((j+h : ℕ) : ℤ) ≤ tail (C e) (j+h) := le_max_left _ _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast a) (width e ((mem_range.mp he).trans_le ht))
    · refine sum_le_sum_of_subset_of_nonneg (range_mono ht) ?_
      intro e he _
      have a : 0 ≤ tail (C e) (j+h) := le_max_right _ _
      exact mul_nonneg (width e (mem_range.mp he)) (by exact_mod_cast a)
  have q : (∑ i ∈ range h, ∑ e ∈ range t, w e * (1 - (x i e : ℝ))) ≤
      ∑ i ∈ range h, ∑ e ∈ range m, w e * mark (k i e) (x i e) h j := by
    refine sum_le_sum ?_
    intro i hi
    have hi' := mem_range.mp hi
    have a : (∑ e ∈ range t, w e * (1-(x i e : ℝ))) =
        ∑ e ∈ range t, w e * mark (k i e) (x i e) h j := by
      refine sum_congr rfl ?_
      intro e he
      have ht' := mem_range.mp he
      unfold mark
      rw [ite_eq_left ((p e ht').trans_le (interlace i e hi' (ht'.trans_le ht)))]
      push_cast
      rfl
    rw [a]
    refine sum_le_sum_of_subset_of_nonneg (range_mono ht) ?_
    intro e he _
    have hx := drop i e hi' (mem_range.mp he)
    have s : 0 ≤ mark (k i e) (x i e) h j := by unfold mark; split <;> omega
    exact mul_nonneg (width e (mem_range.mp he)) (by exact_mod_cast s)
  have f := bound t ht
  simp only [mul_sub, mul_one, sum_sub_distrib, ← sum_mul, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_add] at q g ⊢
  linarith only [f, q, g]

/-- On summing t thresholds the total extra cost is t times the given
prefix error. The retained mass is charged only above height u. -/
theorem interval_bound (m h u t : ℕ) (w : ℕ → ℝ) (err : ℝ) (C B : ℕ → ℤ)
    (k x : ℕ → ℕ → ℤ) (small : h ≤ 2) (width : ∀ e, e < m → 0 ≤ w e)
    (dec : Antitone B)
    (drop : ∀ i e, i < h → e < m → 0 ≤ x i e ∧ x i e ≤ 1)
    (interlace : ∀ i e, i < h → e < m → B e ≤ k i e + h)
    (bound : ∀ z, z ≤ m →
       (∑ e ∈ range z, w e * B e) ≤ (∑ e ∈ range z, w e * C e) +
         h * (∑ e ∈ range z, w e) -
         2 * (∑ i ∈ range h, ∑ e ∈ range z, w e * x i e) + err) :
    (∑ j ∈ range t, ∑ e ∈ range m, w e * tail (B e) (u+j+2)) ≤
      (∑ j ∈ range t, ∑ e ∈ range m, w e * tail (C e) (u+h+j+2)) +
      2 * (∑ i ∈ range h, ∑ e ∈ range m,
        w e * (((1-x i e) * min (t : ℤ) (tail (k i e) u) : ℤ) : ℝ)) + t * err := by
  have a := sum_le_sum (s := range t) (fun j _ =>
    level m h (u+j+2) w err C B k x width dec drop interlace bound)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at a
  refine a.trans (add_le_add (add_le_add (le_of_eq (sum_congr rfl ?_)) ?_) le_rfl)
  · intro j _
    rw [show u+j+2+h = u+h+j+2 by omega]
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [sum_comm]
    refine sum_le_sum ?_
    intro i hi
    rw [sum_comm]
    refine sum_le_sum ?_
    intro e he
    rw [← mul_sum, ← Int.cast_sum]
    exact mul_le_mul_of_nonneg_left
      ((Int.cast_le (R := ℝ)).mpr (mark_cost _ _ _ _ _ small (drop i e (mem_range.mp hi) (mem_range.mp he))))
      (width e (mem_range.mp he))

end WeightedLayers
