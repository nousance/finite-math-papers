module

public import Review.BinaryProductProof.SpanningEvents
public import Review.BinaryProductProof.SpanningLists
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-! # Observations of a table as sums of powers

A rational table `f` gives the sequences `D_g(n) = ∑ f(i,j) S(n+1,i+1) S(n+g+1,j+1)` and the
alternating sum `W(n)`. For the tables that belong to `(x-1)^d (y-1)^d x^s y^t` both are short
sums of powers of products. -/

noncomputable section
namespace SignProjection.Spanning.Tables

open Finset
open scoped Nat

/-- The gap map. -/
def gapMap (g : ℕ) : (ℕ → ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun f n := ∑ i ∈ range (n+1), ∑ j ∈ range (n+g+1),
    f i j * Nat.stirlingSecond (n+1) (i+1) * Nat.stirlingSecond (n+g+1) (j+1)
  map_add' f h := by funext n; simp [add_mul, sum_add_distrib]
  map_smul' c f := by funext n; simp [mul_sum, mul_assoc]

/-- The map to Whitney numbers of the first kind. -/
def weightMap (d : ℕ) : (ℕ → ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun f n := ∑ i ∈ range (n+1), ∑ j ∈ range (2^n),
    Nat.stirlingSecond (n+1) (i+1) * ((-1)^(j+d) * f i j / (j ! : ℚ))
  map_add' f h := by funext n; simp [mul_add, add_div, sum_add_distrib]
  map_smul' c f := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-! ## The Stirling numbers of `n+1` -/

/-- `i! S(n+1,i+1)` is a difference of `x^n` at one. -/
theorem shifted (n i : ℕ) : ((i ! * Nat.stirlingSecond (n+1) (i+1) : ℕ) : ℤ) =
    (fwdDiff (1 : ℕ))^[i] (fun x => (x : ℤ)^n) 1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have h1 := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun x => (x : ℤ)^n) i 1
    have h2 : (i+1)^n = ∑ k ∈ range (i+1), i.choose k * (k ! * Nat.stirlingSecond (n+1) (k+1)) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i)
      have h := pow_eq_sum_onto (n+1) (i+1)
      rw [sum_range_succ', onto_eq, Nat.stirlingSecond_succ_zero, mul_zero, mul_zero, add_zero] at h
      rw [Nat.succ_eq_add_one, ← pow_succ', h, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have c := Nat.add_one_mul_choose_eq i k
      rw [onto_eq, Nat.factorial_succ]
      calc _ = ((i+1).choose (k+1) * (k+1)) * (k ! * Nat.stirlingSecond (n+1) (k+1)) := by ring
        _ = _ := by rw [← c]; ring
    have h2 : (((i+1)^n : ℕ) : ℤ) = _ := congrArg Nat.cast h2
    push_cast at h2
    simp only [smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h1
    rw [add_comm (1 : ℤ), h2, sum_range_succ, sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, one_mul] at h1
    have same : ∑ k ∈ range i, (i.choose k : ℤ) * ((k ! : ℤ) * Nat.stirlingSecond (n+1) (k+1)) =
        ∑ k ∈ range i, (i.choose k : ℤ) * (fwdDiff (1 : ℕ))^[k] (fun x => (x : ℤ)^n) 1 :=
      sum_congr rfl fun k hk => by rw [← ih k (mem_range.mp hk)]; push_cast; ring
    rw [same] at h1
    push_cast
    exact add_left_cancel h1

/-- The coefficient of `(x-1)^i` in `(x-1)^d x^s`, times `i!`. -/
def bit (d s i : ℕ) : ℚ := if d ≤ i then i ! * s.choose (i-d) else 0

/-- One line of an observation. -/
theorem line (d s n : ℕ) :
    ∑ i ∈ range (n+1), bit d s i * Nat.stirlingSecond (n+1) (i+1) = (ev n (s+1) (beta d) : ℚ) := by
  let F : ℕ → ℤ := fun x => (x : ℤ)^n
  let term : ℕ → ℚ := fun i => bit d s i * Nat.stirlingSecond (n+1) (i+1)
  have grow : ∑ i ∈ range (n+1), term i = ∑ i ∈ range (d + (n+1+s)), term i := by
    refine sum_subset (range_subset_range.mpr (by omega)) fun i _ hi => ?_
    simp only [term]
    rw [Nat.stirlingSecond_eq_zero_of_lt (by have := mem_range.not.mp hi; omega), Nat.cast_zero, mul_zero]
  have low : ∑ i ∈ range d, term i = 0 := sum_eq_zero fun i hi => by
    simp only [term, bit]
    rw [ite_eq_right (not_le.mpr (mem_range.mp hi)), zero_mul]
  change ∑ i ∈ range (n+1), term i = _
  rw [grow, sum_range_add, low, zero_add]
  have high : ∀ k, term (d+k) = ((s.choose k * (fwdDiff (1 : ℕ))^[k] ((fwdDiff (1 : ℕ))^[d] F) 1 : ℤ) : ℚ) := by
    intro k
    simp only [term, bit]
    rw [ite_eq_left (Nat.le_add_right d k), Nat.add_sub_cancel_left, ← Function.iterate_add_apply,
      Nat.add_comm k d, ← shifted n (d+k)]
    push_cast; ring
  rw [sum_congr rfl fun k _ => high k, ← Int.cast_sum]
  congr 1
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) ((fwdDiff (1 : ℕ))^[d] F) s 1
  simp only [smul_eq_mul, mul_one, nsmul_eq_mul] at h
  rw [ev_beta, Nat.add_comm s 1, h]
  symm
  refine sum_subset (range_subset_range.mpr (by omega)) fun k _ hk => ?_
  rw [Nat.choose_eq_zero_of_lt (by have := mem_range.not.mp hk; omega), Nat.cast_zero, zero_mul]

/-- A table with separated variables. -/
def atom (d s t : ℕ) : ℕ → ℕ → ℚ := fun i j => bit d s i * bit d t j

theorem gap_atom (d s t g n : ℕ) :
    gapMap g (atom d s t) n = (ev n (s+1) (beta d) : ℚ) * (ev (n+g) (t+1) (beta d) : ℚ) := by
  rw [← line, ← line, sum_mul_sum]
  change ∑ i ∈ range (n+1), ∑ j ∈ range (n+g+1), bit d s i * bit d t j *
    Nat.stirlingSecond (n+1) (i+1) * Nat.stirlingSecond (n+g+1) (j+1) = _
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem weight_atom {d s t n : ℕ} (small : d + t + 1 ≤ 2^d) :
    weightMap d (atom d s t) n = (ev n (s+1) (beta d) : ℚ) * if t = 0 then 1 else 0 := by
  by_cases h : d ≤ n
  · have inner : ∑ j ∈ range (2^n), (-1)^(j+d) * bit d t j / j ! = if t = 0 then (1 : ℚ) else 0 := by
      have le : d + t + 1 ≤ 2^n := small.trans (Nat.pow_le_pow_right (by norm_num) h)
      let u : ℕ → ℚ := fun j => (-1)^(j+d) * bit d t j / (j ! : ℚ)
      have cut : ∑ j ∈ range (2^n), u j = ∑ j ∈ range (d+(t+1)), u j := by
        symm
        refine sum_subset (range_subset_range.mpr (by omega)) fun j _ hj => ?_
        have hj := mem_range.not.mp hj
        simp only [u, bit]
        rw [ite_eq_left (by omega), Nat.choose_eq_zero_of_lt (by omega)]
        simp
      have low : ∑ j ∈ range d, u j = 0 := sum_eq_zero fun j hj => by
        simp only [u, bit]
        rw [ite_eq_right (not_le.mpr (mem_range.mp hj))]
        simp
      have high : ∀ k, u (d+k) = (((-1)^k * t.choose k : ℤ) : ℚ) := by
        intro k
        simp only [u, bit]
        rw [ite_eq_left (Nat.le_add_right d k), Nat.add_sub_cancel_left, show d+k+d = 2*d+k by ring, pow_add,
          pow_mul]
        have : ((d+k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
        push_cast
        norm_num
      change ∑ j ∈ range (2^n), u j = _
      rw [cut, sum_range_add, low, zero_add, sum_congr rfl fun k _ => high k, ← Int.cast_sum,
        Int.alternating_sum_range_choose]
      split <;> simp
    rw [← line, ← inner, sum_mul_sum]
    change ∑ i ∈ range (n+1), ∑ j ∈ range (2^n), Nat.stirlingSecond (n+1) (i+1) *
      ((-1)^(j+d) * (bit d s i * bit d t j) / (j ! : ℚ)) = _
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · have zero : ∀ i ∈ range (n+1), bit d s i = 0 := fun i hi =>
      ite_eq_right (by have := mem_range.mp hi; omega)
    rw [← line, sum_eq_zero fun i hi => by rw [zero i hi, zero_mul], zero_mul]
    change ∑ i ∈ range (n+1), ∑ j ∈ range (2^n), Nat.stirlingSecond (n+1) (i+1) *
      ((-1)^(j+d) * (bit d s i * bit d t j) / (j ! : ℚ)) = _
    exact sum_eq_zero fun i hi => sum_eq_zero fun j _ => by rw [zero i hi]; simp

/-! ## Terms of the products -/

inductive Obs
  | gap (g : ℕ)
  | weight

def Obs.map (d : ℕ) : Obs → (ℕ → ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ)
  | .gap g => gapMap g
  | .weight => weightMap d

/-- The factor of an observation at the second base. -/
def Obs.at (d : ℕ) : Obs → ℕ → ℤ
  | .gap g, j => (j^g : ℕ)
  | .weight, j => if j = 1 then (-1)^d else 0

/-- `∑ c p^n o(j)` over a list of terms `(c,p,j)`. -/
def seen (d : ℕ) (o : Obs) (n : ℕ) : List (ℤ × ℕ × ℕ) → ℤ
  | [] => 0
  | t::T => t.1 * (t.2.1^n : ℕ) * o.at d t.2.2 + seen d o n T

def lineTerms (c : ℤ) (i : ℕ) : ℕ → List ℤ → List (ℤ × ℕ × ℕ)
  | _, [] => []
  | j, e::l => (c*e, i*j, j) :: lineTerms c i (j+1) l

def pairTerms (v : List ℤ) (j : ℕ) : ℕ → List ℤ → List (ℤ × ℕ × ℕ)
  | _, [] => []
  | i, c::u => lineTerms c i j v ++ pairTerms v j (i+1) u

theorem seen_append (d : ℕ) (o : Obs) (n : ℕ) (S T : List (ℤ × ℕ × ℕ)) :
    seen d o n (S ++ T) = seen d o n S + seen d o n T := by
  induction S with
  | nil => simp [seen]
  | cons t S ih => rw [List.cons_append, seen, seen, ih]; ring

theorem gap_line (d g n i j : ℕ) (c : ℤ) (l : List ℤ) :
    seen d (.gap g) n (lineTerms c i j l) = c * (i^n : ℕ) * ev (n+g) j l := by
  induction l generalizing j with
  | nil => simp [lineTerms, seen, ev]
  | cons e l ih => rw [lineTerms, seen, ih, ev, Obs.at]; push_cast; ring

theorem gap_pair (d g n i j : ℕ) (u v : List ℤ) :
    seen d (.gap g) n (pairTerms v j i u) = ev n i u * ev (n+g) j v := by
  induction u generalizing i with
  | nil => simp [pairTerms, seen, ev]
  | cons c u ih => rw [pairTerms, seen_append, gap_line, ih, ev]; ring

theorem weight_line_far (d n i j : ℕ) (hj : 1 < j) (c : ℤ) (l : List ℤ) :
    seen d .weight n (lineTerms c i j l) = 0 := by
  induction l generalizing j with
  | nil => rfl
  | cons e l ih => rw [lineTerms, seen, ih (j+1) (by omega), Obs.at, ite_eq_right (by simp only; omega)]; ring

theorem weight_pair (d n i t : ℕ) (u : List ℤ) {v l : List ℤ} (hv : v = (-1)^d :: l) :
    seen d .weight n (pairTerms v (t+1) i u) = ev n i u * if t = 0 then 1 else 0 := by
  have one : ∀ (c : ℤ) i, seen d .weight n (lineTerms c i (t+1) v) = c * (i^n : ℕ) * if t = 0 then 1 else 0 := by
    intro c i
    rw [hv, lineTerms, seen, weight_line_far d n i _ (by omega), Obs.at]
    have sq : ((-1 : ℤ)^d) * (-1)^d = 1 := by rw [← mul_pow]; norm_num
    by_cases h : t = 0
    · subst h
      simp only [zero_add, mul_one, ite_true]
      rw [add_zero, show c * (-1)^d * ((i^n : ℕ) : ℤ) * (-1)^d = c * ((i^n : ℕ) : ℤ) * ((-1)^d * (-1)^d) by ring,
        sq, mul_one]
    · rw [ite_eq_right (by simp only; omega), ite_eq_right h]; ring
  induction u generalizing i with
  | nil => simp [pairTerms, seen, ev]
  | cons c u ih => rw [pairTerms, seen_append, one, ih, ev]; ring

/-- The symmetric table of `(x-1)^d (y-1)^d (x^s y^t + x^t y^s)`, or without repetition if `s = t`. -/
def shape (d : ℕ) (c : ℕ × ℕ) : ℕ → ℕ → ℚ :=
  if c.1 = c.2 then atom d c.1 c.2 else atom d c.1 c.2 + atom d c.2 c.1

def shapeTerms (d : ℕ) (c : ℕ × ℕ) : List (ℤ × ℕ × ℕ) :=
  if c.1 = c.2 then pairTerms (beta d) (c.2+1) (c.1+1) (beta d)
  else pairTerms (beta d) (c.2+1) (c.1+1) (beta d) ++ pairTerms (beta d) (c.1+1) (c.2+1) (beta d)

theorem seen_shape {d : ℕ} {l : List ℤ} (hd : beta d = (-1)^d :: l) (o : Obs) {c : ℕ × ℕ}
    (h1 : d + c.1 + 1 ≤ 2^d) (h2 : d + c.2 + 1 ≤ 2^d) (n : ℕ) :
    o.map d (shape d c) n = (seen d o n (shapeTerms d c) : ℚ) := by
  have one : ∀ s t, d + t + 1 ≤ 2^d →
      o.map d (atom d s t) n = (seen d o n (pairTerms (beta d) (t+1) (s+1) (beta d)) : ℚ) := by
    intro s t ht
    cases o with
    | gap g => rw [gap_pair]; push_cast; exact gap_atom d s t g n
    | weight =>
      rw [weight_pair d n (s+1) t (beta d) hd]
      push_cast
      exact weight_atom ht
  rw [shape, shapeTerms]
  split
  · exact one _ _ h2
  · rw [map_add, seen_append, Pi.add_apply, one _ _ h2, one _ _ h1]; push_cast; rfl

/-- Distinct powers are independent. -/
theorem powers_independent {M : ℕ} {x : ℕ → ℚ} (h : ∀ n : ℕ, ∑ p ∈ range M, x p * (p : ℚ)^n = 0) :
    ∀ p < M, x p = 0 := by
  have key : (fun p : Fin M => x p) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun p : Fin M => ((p : ℕ) : ℚ))
      (fun p q e => Fin.ext (Nat.cast_injective e)) fun n => ?_
    rw [← h n, sum_range]
  exact fun p hp => congrFun key ⟨p, hp⟩

end SignProjection.Spanning.Tables
