module

public import Review.BinaryProductProof.SharpProduct

@[expose] public section

/-!
# Weighting a product by two different label counts

If i f(i) is strictly convex on the integers in a positive interval,
then the maximum of f(i)^m i^n is still at an endpoint for m ≥ n.
The proof uses the arithmetic-geometric mean inequality only at integer
arguments. This file includes that special case by pairwise averaging.
-/

namespace SignProjection.Labels
open Finset

variable {m n a b : ℕ}

lemma below_average (s : List ℕ) (z : ℕ) (low : s.sum < s.length*z) :
    ∃ i ∈ s, i < z := by
  induction s with
  | nil => simp at low
  | cons a s ih =>
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul] at low
    by_cases small : a < z
    · exact ⟨a,List.mem_cons_self,small⟩
    obtain ⟨i,hi,lt⟩ := ih (by omega)
    exact ⟨i,List.mem_cons_of_mem _ hi,lt⟩

lemma prod_below (z : ℕ) (pos : 0 < z) (s : List ℕ) (low : s.sum < s.length*z) :
    s.prod < z^s.length := by
  induction size : s.length using Nat.strong_induction_on generalizing s with
  | ind q ih =>
    obtain ⟨i,hi,lt⟩ := below_average s z low
    have p := List.perm_cons_erase hi
    rw [p.prod_eq,List.prod_cons,← size,p.length_eq,List.length_cons,pow_succ']
    by_cases all : ∀ j ∈ s, j ≤ z
    · have rest := (s.erase i).prod_le_pow_length z (fun j hj => all j (List.mem_of_mem_erase hj))
      exact (Nat.mul_le_mul_left i rest).trans_lt (Nat.mul_lt_mul_of_pos_right lt (by positivity))
    push Not at all
    obtain ⟨j,hj,gt⟩ := all
    have e := List.perm_cons_erase ((List.mem_erase_of_ne (show j ≠ i by omega)).mpr hj)
    let tail := (s.erase i).erase j
    let new := i+j-z
    have length : (new :: tail).length < q := by
      rw [← size,p.length_eq,List.length_cons,List.length_cons,e.length_eq]
      simp [tail]
    have next : (new :: tail).sum < (new :: tail).length*z := by
      rw [p.sum_eq,p.length_eq,List.sum_cons,List.length_cons,e.sum_eq,e.length_eq] at low
      simp only [List.length_cons,List.sum_cons,Nat.add_mul,one_mul] at low ⊢
      unfold new tail
      omega
    have bound := ih _ length _ next rfl
    rw [List.prod_cons,List.length_cons] at bound
    have le : i*j ≤ z*new := by
      have add : new+z=i+j := by unfold new; omega
      have h := Nat.mul_le_mul_left (j-z) lt.le
      nlinarith only [h,congrArg (i*·) (show j = j-z+z by omega),
        congrArg (z*·) (show j = j-z+z by omega),congrArg (z*·) add]
    rw [e.prod_eq,e.length_eq,List.prod_cons,List.length_cons]
    change i * (j * tail.prod) < z * z ^ (tail.length+1)
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right _ le).trans_lt
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left bound pos

lemma weighted_mean (x y z : ℕ) (n d : ℕ) (bound : x^(n+d) ≤ y^n*z^d) :
    (n+d)*x ≤ n*y+d*z := by
  by_cases zero : x = 0
  · simp [zero]
  by_contra! no
  have h := prod_below x (by omega) (List.replicate n y ++ List.replicate d z) (by
    simpa only [List.sum_append,List.sum_replicate,List.length_append,List.length_replicate,
      smul_eq_mul] using no)
  simp only [List.prod_append,List.prod_replicate,List.length_append,List.length_replicate] at h
  exact (not_le.mpr h) bound

def weight (m n a b : ℕ) := a^m*b^n

lemma compare (f : ℕ → ℕ) (order : n ≤ m)
    (le : weight m n (f a) a ≤ weight m n (f b) b) :
    m*(a*f a) ≤ n*(b*f b) + (m-n)*(a*f b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le order
  rw [Nat.add_sub_cancel_left]
  apply weighted_mean
  unfold weight at le
  simp only [mul_pow,pow_add] at le ⊢
  convert Nat.mul_le_mul_right (a^d) le using 1 <;> ring

theorem endpoints (f : ℕ → ℕ) {lo hi j : ℕ} (pos : 0 < m) (order : n ≤ m)
    (left : lo ≤ j) (right : j ≤ hi)
    (convex : ∀ i, lo < i → i < hi →
      2*(i*f i) < (i-1)*f (i-1)+(i+1)*f (i+1)) :
    weight m n (f j) j ≤ max (weight m n (f lo) lo) (weight m n (f hi) hi) := by
  let window := {i ∈ range (hi+1) | lo ≤ i}
  have iff (i : ℕ) : i ∈ window ↔ lo ≤ i ∧ i ≤ hi := by
    simp only [window,mem_filter,mem_range]
    omega
  have mem := (iff j).mpr ⟨left,right⟩
  obtain ⟨i,hi',top⟩ := exists_max_image window (fun k => weight m n (f k) k) ⟨_,mem⟩
  apply (top _ mem).trans
  obtain ⟨l,u⟩ := (iff i).mp hi'
  rcases l.eq_or_lt with eq|l
  · rw [← eq]; exact le_max_left _ _
  rcases u.eq_or_lt with eq|u
  · rw [eq]; exact le_max_right _ _
  have a := compare f order (top (i-1) ((iff _).mpr (by omega)))
  have b := compare f order (top (i+1) ((iff _).mpr (by omega)))
  have e := congrArg (· * ((m-n)*f i)) (show i = i-1+1 by omega)
  have g := congrArg (· * (i*f i)) (show m=n+(m-n) by omega)
  nlinarith only [a,b,e,g,Nat.mul_lt_mul_of_pos_left (convex i l u) pos]

end SignProjection.Labels
