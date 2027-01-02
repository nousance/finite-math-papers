module

public import Review.BallsConcentrateProof.Fourth

@[expose] public section

/-! # The errors of the best signs at a half-full table -/

noncomputable section
namespace BallsConc
open Finset BallsRect
open scoped Classical

variable {r n : ℕ}

def HalfFull (X : Fin n → Fin n → Bool) : Prop :=
  (∀ i, 2 * #{k | X i k = true} = n) ∧ ∀ k, 2 * #{i | X i k = true} = n

/-- Cells where the table differs from the sign product. -/
def errs (X : Fin n → Fin n → Bool) (s t : Fin n → Bool) : Finset (Fin n × Fin n) :=
  {c | X c.1 c.2 ≠ xor (s c.1) (t c.2)}

def Best (X : Fin n → Fin n → Bool) (s t : Fin n → Bool) : Prop :=
  ∀ s' t', #(errs X s t) ≤ #(errs X s' t')

lemma mem_errs {X : Fin n → Fin n → Bool} {s t : Fin n → Bool} {i k : Fin n} :
    (i, k) ∈ errs X s t ↔ X i k ≠ xor (s i) (t k) := by simp [errs]

lemma tr_errs (X : Fin n → Fin n → Bool) (s t : Fin n → Bool) :
    tr (errs X s t) = errs (fun k i => X i k) t s := by
  ext ⟨k, i⟩; rw [mem_tr, mem_errs, mem_errs, Bool.xor_comm]

lemma half_tr {X : Fin n → Fin n → Bool} (h : HalfFull X) : HalfFull fun k i => X i k :=
  ⟨h.2, h.1⟩

lemma best_tr {X : Fin n → Fin n → Bool} {s t : Fin n → Bool} (h : Best X s t) :
    Best (fun k i => X i k) t s := by
  intro s' t'
  rw [← tr_errs X s t, ← tr_errs X t' s']; unfold tr; rw [card_map, card_map]; exact h _ _

lemma row_balance {f g : Fin n → Bool} (hf : 2 * #{k | f k = true} = n)
    (hg : 2 * #{k | g k = true} = n) (b : Bool) :
    #{k | f k ≠ xor b (g k) ∧ g k = true} = #{k | f k ≠ xor b (g k) ∧ g k = false} := by
  have a1 := split_card (fun k => f k) (univ.filter fun k => g k = true) true
  have a2 := split_card (fun k => g k) (univ.filter fun k => f k = true) true
  have a3 := split_card (fun k => g k) (univ : Finset (Fin n)) true
  have a4 := split_card (fun k => f k) (univ.filter fun k => g k = false) true
  rw [filter_filter, filter_filter] at a1 a2 a4
  rw [card_univ, Fintype.card_fin] at a3
  simp only [Bool.not_true] at a1 a2 a3 a4
  have c1 : #{k | g k = true ∧ f k = true} = #{k | f k = true ∧ g k = true} := by
    simp_rw [and_comm]
  have c2 : #{k | g k = false ∧ f k = true} = #{k | f k = true ∧ g k = false} := by
    simp_rw [and_comm]
  cases b
  · have e1 : #{k | f k ≠ xor false (g k) ∧ g k = true} = #{k | g k = true ∧ f k = false} := by
      congr 1; ext k; simp only [mem_filter, mem_univ, true_and]; cases f k <;> cases g k <;> simp
    have e2 : #{k | f k ≠ xor false (g k) ∧ g k = false} = #{k | f k = true ∧ g k = false} := by
      congr 1; ext k; simp only [mem_filter, mem_univ, true_and]; cases f k <;> cases g k <;> simp
    rw [e1, e2]; omega
  · have e1 : #{k | f k ≠ xor true (g k) ∧ g k = true} = #{k | f k = true ∧ g k = true} := by
      congr 1; ext k; simp only [mem_filter, mem_univ, true_and]; cases f k <;> cases g k <;> simp
    have e2 : #{k | f k ≠ xor true (g k) ∧ g k = false} = #{k | g k = false ∧ f k = false} := by
      congr 1; ext k; simp only [mem_filter, mem_univ, true_and]; cases f k <;> cases g k <;> simp
    rw [e1, e2]; omega

lemma balanced_errs {X : Fin n → Fin n → Bool} {s t : Fin n → Bool} (h : HalfFull X)
    (hs : 2 * #{i | s i = true} = n) (ht : 2 * #{k | t k = true} = n) :
    Balanced (errs X s t) s t := by
  constructor
  · intro i
    simp only [mem_errs]
    exact row_balance (h.1 i) ht (s i)
  · intro k
    simp only [mem_errs]
    simp_rw [Bool.xor_comm _ (t k)]
    exact row_balance (h.2 k) hs (t k)

/-- No column has more than half of its cells in error. -/
lemma best_col {X : Fin n → Fin n → Bool} {s t : Fin n → Bool} (h : Best X s t) (k : Fin n) :
    2 * #{i | (i, k) ∈ errs X s t} ≤ n := by
  have cnt (t : Fin n → Bool) : #(errs X s t) = ∑ k, #{i | (i, k) ∈ errs X s t} := by
    rw [← card_sigma]
    refine card_bij' (fun c _ => ⟨c.2, c.1⟩) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_ <;>
      intros <;> simp_all
  have hm := h s (Function.update t k (!t k))
  rw [cnt, cnt, ← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ _ (mem_univ k)] at hm
  have e1 : ∑ k' ∈ univ.erase k, #{i | (i, k') ∈ errs X s (Function.update t k (!t k))} =
      ∑ k' ∈ univ.erase k, #{i | (i, k') ∈ errs X s t} := by
    refine sum_congr rfl fun k' hk' => ?_
    congr 1; ext i
    simp only [mem_filter, mem_univ, true_and, mem_errs, Function.update_of_ne (mem_erase.mp hk').1]
  have e2 : #{i | (i, k) ∈ errs X s (Function.update t k (!t k))} + #{i | (i, k) ∈ errs X s t} = n := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => (i, k) ∈ errs X s t)
    rw [card_univ, Fintype.card_fin] at this
    rw [add_comm]
    refine Eq.trans ?_ this
    congr 2; ext i
    simp only [mem_filter, mem_univ, true_and, mem_errs, Function.update_self]
    cases X i k <;> cases s i <;> cases t k <;> simp
  rw [e1] at hm
  omega

/-- An error in every row and no column with more than half of the rows. -/
lemma pick_rows {b : ℕ} {H : Finset (Fin n × Fin b)} (h1 : ∀ i, ∃ k, (i, k) ∈ H)
    (h2 : ∀ k, 2 * #{i | (i, k) ∈ H} ≤ n) {j : ℕ} (hn : 2 * j ≤ n) (n0 : 0 < n) :
    ∃ (E : Finset (Fin n)) (u : Fin n → Fin b), #E = 2 * j ∧ (∀ i, (i, u i) ∈ H) ∧
      ∀ k, #{i ∈ E | u i = k} ≤ j := by
  choose u hu using h1
  let d (k : Fin b) := #{i | u i = k}
  have d2 (k) : 2 * d k ≤ n := by
    refine le_trans (Nat.mul_le_mul_left 2 (card_le_card fun i hi => ?_)) (h2 k)
    have := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, this ▸ hu i⟩
  have tot : ∑ k, d k = n := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (f := u) (t := univ)
      (fun i _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at this; exact this.symm
  have ch (k : Fin b) : ∃ W ⊆ ({i | u i = k} : Finset (Fin n)), #W = min (d k) j :=
    exists_subset_card_eq (min_le_left _ _)
  choose W hW cW using ch
  have cU : #(univ.biUnion W) = ∑ k, min (d k) j := by
    rw [card_biUnion]
    · exact sum_congr rfl fun k _ => cW k
    · intro k _ k' _ hne
      refine disjoint_left.mpr fun i hi hi' => hne ?_
      exact (mem_filter.mp (hW k hi)).2.symm.trans (mem_filter.mp (hW k' hi')).2
  have big : 2 * j ≤ ∑ k, min (d k) j := by
    have st : ∀ k ∈ (univ : Finset (Fin b)), 2 * j * d k ≤ min (d k) j * n := by
      intro k _
      rcases le_total (d k) j with h | h
      · rw [min_eq_left h, mul_comm]; exact Nat.mul_le_mul_left _ hn
      · rw [min_eq_right h]
        calc 2 * j * d k = j * (2 * d k) := by ring
          _ ≤ j * n := Nat.mul_le_mul_left _ (d2 k)
    have := sum_le_sum st
    rw [← mul_sum, tot, ← sum_mul] at this
    exact Nat.le_of_mul_le_mul_right this (by omega)
  rw [← cU] at big
  obtain ⟨E, hE, cE⟩ := exists_subset_card_eq big
  refine ⟨E, u, cE, hu, fun k => ?_⟩
  refine le_trans (card_le_card fun i hi => ?_) ((cW k).le.trans (min_le_right _ _))
  obtain ⟨g1, g2⟩ := mem_filter.mp hi
  obtain ⟨k', -, hk'⟩ := mem_biUnion.mp (hE g1)
  have := (mem_filter.mp (hW k' hk')).2
  rw [← g2, this]; exact hk'

lemma every_row (hr : 1 ≤ r) {b : ℕ} {H : Finset (Fin n × Fin b)} (h1 : ∀ i, ∃ k, (i, k) ∈ H)
    (h2 : ∀ k, 2 * #{i | (i, k) ∈ H} ≤ n) {j : ℕ} (hj : 1 ≤ j) (hn : 2 * j ≤ n) : P r H < z r j := by
  obtain ⟨E, u, hE, hu, load⟩ := pick_rows h1 h2 hn (by omega)
  exact unbalanced hr hj H E hE u (fun i _ => hu i) load

/-- Unbalanced column signs. -/
lemma unbalanced_col (hr : 1 ≤ r) {X : Fin n → Fin n → Bool} {s t : Fin n → Bool} (h : HalfFull X)
    (hb : Best X s t) (ht : 2 * #{k | t k = true} ≠ n) {j : ℕ} (hj : 1 ≤ j) (hn : 2 * j ≤ n) :
    P r (errs X s t) < z r j := by
  refine every_row hr (fun i => ?_) (best_col hb) hj hn
  by_contra hne
  push Not at hne
  simp only [mem_errs, not_not] at hne
  have hi := h.1 i
  simp_rw [hne] at hi
  refine ht ?_
  cases hs : s i <;> rw [hs] at hi
  · simpa using hi
  · have a3 := split_card (fun k => t k) (univ : Finset (Fin n)) true
    rw [card_univ, Fintype.card_fin] at a3
    simp only [Bool.not_true, Bool.true_xor, Bool.not_eq_true'] at a3 hi
    omega

lemma either (hr : 1 ≤ r) {X : Fin n → Fin n → Bool} {s t : Fin n → Bool} (h : HalfFull X)
    (hb : Best X s t) {j : ℕ} (hj : 1 ≤ j) (hn : 2 * j ≤ n) :
    Balanced (errs X s t) s t ∨ P r (errs X s t) < z r j := by
  by_cases ht : 2 * #{k | t k = true} = n
  · by_cases hs : 2 * #{i | s i = true} = n
    · exact Or.inl (balanced_errs h hs ht)
    · right
      have := unbalanced_col hr (half_tr h) (best_tr hb) hs hj hn
      rwa [← tr_errs, P_tr] at this
  · exact Or.inr (unbalanced_col hr h hb ht hj hn)

end BallsConc
