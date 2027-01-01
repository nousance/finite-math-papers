module

public import FiniteMath.Extensions.LayerCost

@[expose] public section

/-!
The path inequality for a principal extension of width h, at one prime.

The hypotheses are the prefix bound on group sizes (C11), the
interlacing of layer heights and the allowed range of a cyclic drop.
Only the numerical deduction (C12)-(C13) is made here.
-/

namespace LayerPath

open Finset LayerCost

private theorem positive_prefix (m j : ℕ) (B : ℕ → ℤ) (dec : Antitone B) :
    ∃ t ≤ m, (∀ e, e < t → (j : ℤ) < B e) ∧
      (∑ e ∈ range m, tail (B e) j) = ∑ e ∈ range t, (B e - j) := by
  induction m with
  | zero => exact ⟨0,le_rfl,by simp,by simp⟩
  | succ m ih =>
    by_cases h : (j : ℤ) < B m
    · have p (e : ℕ) (he : e < m+1) : (j : ℤ) < B e := h.trans_le (dec (by omega))
      refine ⟨m+1,le_rfl,p,sum_congr rfl ?_⟩
      intro e he
      exact max_eq_left (sub_nonneg.mpr (p e (mem_range.mp he)).le)
    obtain ⟨t,ht,q,eq⟩ := ih
    refine ⟨t,by omega,q,?_⟩
    rw [sum_range_succ, eq, show tail (B m) j = 0 from max_eq_right (by omega), add_zero]

def mark (k x : ℤ) (h j : ℕ) : ℤ :=
  if (j : ℤ) < k + h then 1-x else 0

theorem one_level (m h j : ℕ) (C B : ℕ → ℤ) (k x : ℕ → ℕ → ℤ)
    (dec : Antitone B) (drop : ∀ i e, i < h → e < m → 0 ≤ x i e ∧ x i e ≤ 1)
    (interlace : ∀ i e, i < h → e < m → B e ≤ k i e + h)
    (bound : ∀ t, t ≤ m →
       (∑ e ∈ range t, B e) ≤ (∑ e ∈ range t, C e) + (h : ℤ) * t -
         2 * (∑ i ∈ range h, ∑ e ∈ range t, x i e)) :
    (∑ e ∈ range m, tail (B e) j) ≤ (∑ e ∈ range m, tail (C e) (j+h)) +
      2 * (∑ i ∈ range h, ∑ e ∈ range m, mark (k i e) (x i e) h j) := by
  obtain ⟨t,ht,p,eq⟩ := positive_prefix m j B dec
  rw [eq]
  have g : (∑ e ∈ range t, (C e - (↑(j+h) : ℤ))) ≤
      ∑ e ∈ range m, tail (C e) (j+h) := by
    refine (sum_le_sum (s := range t)
      (g := fun e => tail (C e) (j+h)) (fun e _ => le_max_left _ _)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono ht) (fun _ _ _ => le_max_right _ _)
  have q : (∑ i ∈ range h, ∑ e ∈ range t, (1-x i e)) ≤
      ∑ i ∈ range h, ∑ e ∈ range m, mark (k i e) (x i e) h j := by
    refine sum_le_sum ?_
    intro i hi
    have hi' := mem_range.mp hi
    have a : (∑ e ∈ range t, (1-x i e)) =
        ∑ e ∈ range t, mark (k i e) (x i e) h j := by
      refine sum_congr rfl ?_
      intro e he
      have ht' := mem_range.mp he
      exact (ite_eq_left ((p e ht').trans_le (interlace i e hi' (ht'.trans_le ht)))).symm
    rw [a]
    refine sum_le_sum_of_subset_of_nonneg (range_mono ht) ?_
    intro e he _
    have hx := drop i e hi' (mem_range.mp he)
    unfold mark
    split <;> omega
  have f := bound t ht
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add] at q g ⊢
  linarith only [f, q, g]

theorem mark_cost (k x : ℤ) (h u t : ℕ) (hh : h ≤ 2)
    (dx : 0 ≤ x ∧ x ≤ 1) :
    (∑ j ∈ range t, mark k x h (u+j+2)) ≤
      (1-x) * min (t : ℤ) (tail k u) := by
  let n := min t (k - (u : ℤ)).toNat
  have eq : (∑ j ∈ range t, mark k x h (u+j+2)) =
      ∑ j ∈ range n, mark k x h (u+j+2) := by
    refine (sum_subset (range_mono (show n ≤ t from min_le_left ..)) ?_).symm
    intro j hj hnj
    simp only [mem_range, n] at hj hnj
    unfold mark
    rw [ite_eq_right (by omega)]
  rw [eq]
  have a : (∑ j ∈ range n, mark k x h (u+j+2)) ≤ ∑ _j ∈ range n, (1-x) := by
    refine sum_le_sum ?_
    intro j _
    unfold mark
    split <;> omega
  refine a.trans_eq ?_
  simp only [sum_const, card_range, nsmul_eq_mul]
  have : (n : ℤ) = min (t : ℤ) (tail k u) := by unfold n tail; omega
  rw [this, mul_comm]

/-- The entire interval moves to higher levels at the previous node.
The last term includes all retained layers, with zero cost at height ≤ u. -/
theorem interval (m h u t : ℕ) (C B : ℕ → ℤ) (k x : ℕ → ℕ → ℤ)
    (width : h ≤ 2) (dec : Antitone B)
    (drop : ∀ i e, i < h → e < m → 0 ≤ x i e ∧ x i e ≤ 1)
    (interlace : ∀ i e, i < h → e < m → B e ≤ k i e + h)
    (bound : ∀ z, z ≤ m →
       (∑ e ∈ range z, B e) ≤ (∑ e ∈ range z, C e) + (h : ℤ) * z -
         2 * (∑ i ∈ range h, ∑ e ∈ range z, x i e)) :
    (∑ j ∈ range t, ∑ e ∈ range m, tail (B e) (u+j+2)) ≤
      (∑ j ∈ range t, ∑ e ∈ range m, tail (C e) (u+h+j+2)) +
      2 * (∑ i ∈ range h, ∑ e ∈ range m, (1-x i e) * min (t : ℤ) (tail (k i e) u)) := by
  have a := sum_le_sum (s := range t) (fun j _ =>
    one_level m h (u+j+2) C B k x dec drop interlace bound)
  rw [sum_add_distrib, ← mul_sum] at a
  refine a.trans (add_le_add (le_of_eq (sum_congr rfl ?_)) ?_)
  · intro j _
    rw [show u+j+2+h = u+h+j+2 by omega]
  · apply mul_le_mul_of_nonneg_left _ (by decide : (0 : ℤ) ≤ 2)
    rw [sum_comm]
    refine sum_le_sum ?_
    intro i hi
    rw [sum_comm]
    refine sum_le_sum ?_
    intro e he
    exact mark_cost _ _ _ _ _ width (drop i e (mem_range.mp hi) (mem_range.mp he))

end LayerPath
