module

public import Review.SymmBiasTemplateProof.Events
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-! # The exact probabilities of the two templates -/

noncomputable section
namespace FiniteMath.SymmBias
open Finset Matrix
open scoped Classical

/-- A product event has the product of the entry probabilities. -/
theorem prob_box {n : ℕ} (p : ℝ) (A : Fin n → Fin n → Finset Bool)
    (S : (Fin n → Fin n → Bool) → Prop) (hS : ∀ ω, S ω ↔ ∀ i j, ω i j ∈ A i j) :
    prob (bits n p) S = ∏ i, ∏ j, ∑ b ∈ A i j, (if b then p else 1-p) := by
  have e : (univ.filter S) = Fintype.piFinset fun i => Fintype.piFinset (A i) := by
    ext ω; simp [hS]
  unfold prob
  rw [e]
  have h1 : ∀ i, ∏ j, ∑ b ∈ A i j, (if b then p else 1-p) =
      ∑ r ∈ Fintype.piFinset (A i), ∏ j, (if r j then p else 1-p) := fun i =>
    prod_univ_sum (A i) (fun _ b => if b then p else 1-p)
  simp only [h1]
  rw [prod_univ_sum]
  rfl

theorem bool_dec (b : Bool) (P : Prop) [Decidable P] : b = decide P ↔ (b = true ↔ P) := by
  by_cases h : P <;> cases b <;> simp [h]

/-- The cost of one position: `q` tells whether it is prescribed, `r` whether as an edge. -/
theorem box_cost {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (q r : ℕ → ℕ → Prop)
    (S : (Fin n → Fin n → Bool) → Prop)
    (hS : ∀ ω, S ω ↔ ∀ i j : Fin n, q i j → (ω i j = true ↔ r i j)) :
    0 < prob (bits n p) S ∧ -Real.logb 2 (prob (bits n p) S) = ∑ j ∈ range n, ∑ i ∈ range n,
      (if q i j then (Real.logb 2 (1/p) + if r i j then 0 else Real.logb 2 (p/(1-p))) else 0) := by
  have p1 : 0 < 1-p := by linarith
  let g : ℕ → ℕ → ℝ := fun i j => if q i j then (if r i j then p else 1-p) else 1
  have g0 : ∀ i j, 0 < g i j := fun i j => by
    simp only [g]; split
    · split <;> assumption
    · exact one_pos
  have e : prob (bits n p) S = ∏ i : Fin n, ∏ j : Fin n, g i j := by
    rw [prob_box p (fun i j => if q i j then {decide (r i j)} else univ) S (fun ω => by
      rw [hS]
      refine forall_congr' fun i => forall_congr' fun j => ?_
      by_cases h : q i j
      · by_cases h' : r i j <;> simp [h, h']
      · simp [h])]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    by_cases h : q i j
    · by_cases h' : r i j <;> simp [g, h, h']
    · simp [g, h]
  have lg : ∀ i j, -Real.logb 2 (g i j) =
      (if q i j then (Real.logb 2 (1/p) + if r i j then 0 else Real.logb 2 (p/(1-p))) else 0) := by
    intro i j
    simp only [g]
    by_cases h : q i j
    · by_cases h' : r i j
      · simp only [h, h', if_true, add_zero, one_div, Real.logb_inv]
      · simp only [h, h', if_true, if_false, one_div, Real.logb_inv]
        rw [Real.logb_div hp.ne' p1.ne']; ring
    · simp only [h, if_false, Real.logb_one, neg_zero]
  refine ⟨e ▸ Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => g0 _ _, ?_⟩
  rw [e, Real.logb_prod _ _ fun i _ => (Finset.prod_pos fun j _ => g0 _ _).ne', ← sum_neg_distrib,
    sum_comm' (t' := range n) (s' := fun _ => range n) (by simp [and_comm])]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, _) n]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.logb_prod _ _ fun j _ => (g0 _ _).ne', ← sum_neg_distrib,
    ← Fin.sum_univ_eq_sum_range (fun j => _) n]
  exact sum_congr rfl fun j _ => lg i j

theorem column_sum (n j : ℕ) (hj : j < n) (f : ℕ → ℝ) (hf : ∀ i, j ≤ i → f i = 0) :
    ∑ i ∈ range n, f i = ∑ i ∈ range j, f i := by
  symm
  refine sum_subset (range_subset_range.2 hj.le) fun i _ hi => hf i (by simpa using hi)

/-- Vertices before `a + m` in the class of `a + m`. -/
theorem class_count {a h : ℕ} (hh : 1 ≤ h) (m : ℕ) :
    ((range (a+m)).filter fun i => a ≤ i ∧ part a h i = part a h (a+m)).card = m/h := by
  rw [← count_mod h hh m]
  symm
  refine card_bij (fun i _ => a+i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    have h1' := mem_range.1 h1
    refine mem_filter.2 ⟨mem_range.2 (by omega), by omega, ?_⟩
    simp only [part, Nat.add_sub_cancel_left]; exact h2
  · intro i _ i' _ e; omega
  · intro i hi
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hi
    have h1' := mem_range.1 h1
    refine ⟨i-a, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, by omega⟩
    simp only [part, Nat.add_sub_cancel_left] at h3; exact h3

theorem tw_prob {n a h : ℕ} (ha : a ≤ n) (hh : 1 ≤ h) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < prob (bits n p) (twEvent n a h) ∧ -Real.logb 2 (prob (bits n p) (twEvent n a h)) =
      cost (Real.logb 2 (1/p)) (Real.logb 2 (p/(1-p))) n ((a:ℝ)*(a-1)/2) (n-a) h := by
  obtain ⟨h0, h1⟩ := box_cost (n := n) hp hp1 (fun i j => i < j ∧ a ≤ j)
    (fun i j => i < a ∨ part a h i ≠ part a h j) (twEvent n a h) (fun ω => by
      unfold twEvent
      exact forall_congr' fun i => forall_congr' fun j =>
        ⟨fun H h => (bool_dec _ _).1 (H h.1 h.2), fun H h h' => (bool_dec _ _).2 (H ⟨h, h'⟩)⟩)
  refine ⟨h0, h1.trans ?_⟩
  clear h0 h1
  set L := Real.logb 2 (1/p)
  set D := Real.logb 2 (p/(1-p))
  obtain ⟨m, rfl⟩ : ∃ m, n = a+m := ⟨n-a, by omega⟩
  let f : ℕ → ℕ → ℝ := fun i j =>
    if i < j ∧ a ≤ j then (L + if i < a ∨ part a h i ≠ part a h j then 0 else D) else 0
  have col : ∀ j, a+m > j → ∑ i ∈ range (a+m), f i j = ∑ i ∈ range j, f i j := fun j hj =>
    column_sum _ _ hj _ fun i hi => ite_eq_right (by omega)
  refine Eq.trans (sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    (show _ = f i j from by simp only [f]; congr)) ?_
  rw [sum_congr rfl fun j hj => col j (mem_range.1 hj)]
  have main : ∀ m : ℕ, ∑ j ∈ range (a+m), ∑ i ∈ range j, f i j =
      L*(((a+m:ℕ):ℝ)*((a+m:ℕ)-1)/2 - (a:ℝ)*(a-1)/2) + D*(same h m) := by
    intro m
    induction m with
    | zero =>
      rw [add_zero, sum_eq_zero, same, range_zero, sum_empty]
      · simp
      · intro j hj; exact sum_eq_zero fun i _ => ite_eq_right (by have := mem_range.1 hj; omega)
    | succ m ih =>
      rw [← add_assoc, sum_range_succ, ih]
      have e : ∑ i ∈ range (a+m), f i (a+m) = L*((a+m:ℕ):ℝ) + D*((m/h:ℕ):ℝ) := by
        rw [← class_count (a := a) hh m, card_filter, Nat.cast_sum, mul_sum]
        have : L*((a+m:ℕ):ℝ) = ∑ _i ∈ range (a+m), L := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
        rw [this, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.1 hi
        simp only [f]
        rw [ite_eq_left ⟨hi', by omega⟩]
        by_cases hc : i < a ∨ part a h i ≠ part a h (a+m)
        · rw [ite_eq_left hc, ite_eq_right (by rintro ⟨u, v⟩; rcases hc with hc | hc; omega; exact hc v)]
          simp
        · push Not at hc
          rw [ite_eq_right (by push Not; exact hc), ite_eq_left hc]; simp
      have e2 : same h (m+1) = same h m + m/h := by rw [same, sum_range_succ, count_mod h hh]; rfl
      rw [e, e2]; push_cast; ring
  rw [main m, same_eq h hh, cost, Nat.add_sub_cancel_left]

theorem ind_prob {n a h : ℕ} (ha : a ≤ n) (hh : 1 ≤ h) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < prob (bits n p) (indEvent n a h) ∧ -Real.logb 2 (prob (bits n p) (indEvent n a h)) =
      cost (Real.logb 2 (1/p)) (Real.logb 2 (p/(1-p))) n ((a:ℝ)*(a-1)/2 + a*(n-a)) (n-a) h := by
  obtain ⟨h0, h1⟩ := box_cost (n := n) hp hp1 (fun i j => i < j ∧ a ≤ i)
    (fun i j => part a h i ≠ part a h j) (indEvent n a h) (fun ω => by
      unfold indEvent
      exact forall_congr' fun i => forall_congr' fun j =>
        ⟨fun H h => (bool_dec _ _).1 (H h.1 h.2), fun H h h' => (bool_dec _ _).2 (H ⟨h, h'⟩)⟩)
  refine ⟨h0, h1.trans ?_⟩
  clear h0 h1
  set L := Real.logb 2 (1/p)
  set D := Real.logb 2 (p/(1-p))
  obtain ⟨m, rfl⟩ : ∃ m, n = a+m := ⟨n-a, by omega⟩
  let f : ℕ → ℕ → ℝ := fun i j =>
    if i < j ∧ a ≤ i then (L + if part a h i ≠ part a h j then 0 else D) else 0
  have col : ∀ j, a+m > j → ∑ i ∈ range (a+m), f i j = ∑ i ∈ range j, f i j := fun j hj =>
    column_sum _ _ hj _ fun i hi => ite_eq_right (by omega)
  refine Eq.trans (sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    (show _ = f i j from by simp only [f]; congr)) ?_
  rw [sum_congr rfl fun j hj => col j (mem_range.1 hj)]
  have main : ∀ m : ℕ, ∑ j ∈ range (a+m), ∑ i ∈ range j, f i j =
      L*((m:ℝ)*(m-1)/2) + D*(same h m) := by
    intro m
    induction m with
    | zero =>
      rw [add_zero, sum_eq_zero, same, range_zero, sum_empty]
      · simp
      · intro j hj; exact sum_eq_zero fun i hi => ite_eq_right (by
          have := mem_range.1 hj; have := mem_range.1 hi; omega)
    | succ m ih =>
      rw [← add_assoc, sum_range_succ, ih]
      have c : ((range (a+m)).filter fun i => a ≤ i).card = m := by
        have : ((range (a+m)).filter fun i => a ≤ i) = Ico a (a+m) := by
          ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
        rw [this, Nat.card_Ico]; omega
      have e : ∑ i ∈ range (a+m), f i (a+m) = L*(m:ℝ) + D*((m/h:ℕ):ℝ) := by
        have c' : (m:ℝ) = ((range (a+m)).filter fun i => a ≤ i).card := by rw [c]
        conv_rhs => rw [c']
        rw [← class_count (a := a) hh m, card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, mul_sum,
          mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.1 hi
        simp only [f]
        by_cases ha : a ≤ i
        · rw [ite_eq_left ⟨hi', ha⟩, ite_eq_left ha]
          by_cases hc : part a h i = part a h (a+m)
          · rw [ite_eq_right (not_not.2 hc), ite_eq_left ⟨ha, hc⟩]; simp
          · rw [ite_eq_left hc, ite_eq_right fun h => hc h.2]; simp
        · rw [ite_eq_right fun h => ha h.2, ite_eq_right ha, ite_eq_right fun h => ha h.1]; simp
      have e2 : same h (m+1) = same h m + m/h := by rw [same, sum_range_succ, count_mod h hh]; rfl
      rw [e, e2]; push_cast; ring
  rw [main m, same_eq h hh, cost, Nat.add_sub_cancel_left]
  push_cast; ring

end FiniteMath.SymmBias
