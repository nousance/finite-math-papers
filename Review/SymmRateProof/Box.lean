module

public import Review.SymmRateProof.Branch

@[expose] public section

/-! # The cost of the prescribed entries -/

noncomputable section
namespace FiniteMath.SymmRate
open Finset Matrix FiniteMath.SymmBias
open scoped Classical

/-- The more likely bit. -/
def lik (p : ℝ) : Bool := decide (1/2 < p)

theorem bern_lik (p : ℝ) (i j : ℕ) (x : Bool) :
    bern p i j x = if x = lik p then max p (1-p) else min p (1-p) := by
  by_cases h : 1/2 < p
  · have h' : 1-p ≤ p := by linarith
    cases x <;> simp [bern, lik, h'] <;> intro _ <;> linarith
  · have h' : p ≤ 1-p := by linarith
    cases x <;> simp [bern, lik, h'] <;> intro _ <;> linarith

theorem swap_sum (n : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, g i j = ∑ j ∈ range n, ∑ i ∈ range n, g i j := by
  rw [sum_comm, ← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range n, g i j) n]
  exact sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun i => g i j) n

/-- Prescribed likely entries cost `log (1/q)` bits each, unlikely ones and the diagonal cost
at most `log (1/(1-q))` more. -/
theorem box_log {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (n : ℕ) (Q : ℕ → ℕ → Prop) (r : ℕ → ℕ → Bool)
    (hQ : ∀ i j, Q i j → i ≤ j) (Z : ℝ)
    (hZ : ∀ j < n, (((range j).filter fun i => Q i j ∧ r i j ≠ lik p).card : ℝ) ≤ Z)
    (N : ℝ) (hN : ((∑ j ∈ range n, ((range j).filter fun i => Q i j).card : ℕ):ℝ) = N) :
    0 < boxProb p n Q r ∧ -Real.logb 2 (boxProb p n Q r) ≤
      Real.logb 2 (1/max p (1-p)) * N +
        Real.logb 2 (1/min p (1-p)) * (n*(Z+1)) := by
  rw [← hN]
  set L := Real.logb 2 (1/max p (1-p)) with hL
  set D := Real.logb 2 (1/min p (1-p)) with hD
  have q0 : 0 < max p (1-p) := lt_max_of_lt_left hp
  have q1 : max p (1-p) < 1 := max_lt hp1 (by linarith)
  have m0 : 0 < min p (1-p) := lt_min hp (by linarith)
  have L0 : 0 ≤ L := Real.logb_nonneg (by norm_num) ((one_le_div q0).2 q1.le)
  have LD : L ≤ D := Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (one_div_le_one_div_of_le m0 (min_le_max))
  have b0 : ∀ i j x, 0 < bern p i j x := fun i j x => by rw [bern_lik]; split <;> assumption
  have bl : ∀ i j x, -Real.logb 2 (bern p i j x) = if x = lik p then L else D := fun i j x => by
    rw [bern_lik]; split <;> rw [← Real.logb_inv, ← one_div]
  let g : ℕ → ℕ → ℝ := fun i j => if Q i j then bern p i j (r i j) else 1
  have g0 : ∀ i j, 0 < g i j := fun i j => by
    simp only [g]; split
    · exact b0 _ _ _
    · exact one_pos
  let c : ℕ → ℕ → ℝ := fun i j => if Q i j then (if r i j = lik p then L else D) else 0
  have lg : ∀ i j, -Real.logb 2 (g i j) = c i j := fun i j => by
    simp only [g, c]; split
    · exact bl _ _ _
    · simp
  have e : boxProb p n Q r = ∏ i : Fin n, ∏ j : Fin n, g i j := rfl
  refine ⟨e ▸ Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => g0 _ _, ?_⟩
  have e2 : -Real.logb 2 (boxProb p n Q r) = ∑ j ∈ range n, ∑ i ∈ range n, c i j := by
    rw [e, Real.logb_prod _ _ fun i _ => (Finset.prod_pos fun j _ => g0 _ _).ne', ← sum_neg_distrib,
      ← swap_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.logb_prod _ _ fun j _ => (g0 _ _).ne', ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => lg i j
  rw [e2]
  have D0 := L0.trans LD
  have col : ∀ j ∈ range n, ∑ i ∈ range n, c i j ≤
      L*(((range j).filter fun i => Q i j).card:ℝ) + D*(Z+1) := by
    intro j hj
    have hj' := mem_range.1 hj
    have s1 : ∑ i ∈ range n, c i j = ∑ i ∈ range (j+1), c i j := by
      symm
      refine sum_subset (range_subset_range.2 hj') fun i _ hi => ite_eq_right fun hq => hi ?_
      exact mem_range.2 (Nat.lt_succ_of_le (hQ i j hq))
    rw [s1, sum_range_succ]
    have d1 : c j j ≤ D := by
      simp only [c]; split
      · split
        · exact LD
        · exact le_rfl
      · exact D0
    have s2 : ∑ i ∈ range j, c i j ≤ L*(((range j).filter fun i => Q i j).card:ℝ) +
        D*(((range j).filter fun i => Q i j ∧ r i j ≠ lik p).card:ℝ) := by
      rw [card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      simp only [c]
      by_cases h1 : Q i j <;> by_cases h2 : r i j = lik p <;> simp [h1, h2]
      exact L0
    have := mul_le_mul_of_nonneg_left (hZ j hj') D0
    linarith
  refine (sum_le_sum col).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_sum, mul_sum]
  ring

theorem count_free (a m : ℕ) : ((∑ j ∈ range (a+m), ((range j).filter fun i => i ≤ j ∧ a ≤ j).card : ℕ):ℝ) =
    ((a+m:ℕ):ℝ)*((a+m:ℕ)-1)/2 - (a:ℝ)*(a-1)/2 := by
  induction m with
  | zero =>
    rw [sum_eq_zero]
    · simp
    · intro j hj
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _ h; have := mem_range.1 hj; omega
  | succ m ih =>
    rw [← add_assoc, sum_range_succ, Nat.cast_add, ih, filter_true_of_mem fun i hi =>
      ⟨(mem_range.1 hi).le, by omega⟩, card_range]
    push_cast; ring

theorem count_hub (m a : ℕ) : ((∑ j ∈ range (m+a), ((range j).filter fun i => i ≤ j ∧ j < m).card : ℕ):ℝ) =
    (m:ℝ)*(m-1)/2 := by
  induction a with
  | zero =>
    have : ∀ k ≤ m, ((∑ j ∈ range k, ((range j).filter fun i => i ≤ j ∧ j < m).card : ℕ):ℝ) = (k:ℝ)*(k-1)/2 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [sum_range_succ, Nat.cast_add, ih (by omega), filter_true_of_mem fun i hi =>
          ⟨(mem_range.1 hi).le, by omega⟩, card_range]
        push_cast; ring
    exact this m le_rfl
  | succ a ih =>
    rw [← add_assoc, sum_range_succ, filter_eq_empty_iff.2 fun i _ h => by omega, card_empty,
      add_zero, ih]

end FiniteMath.SymmRate
