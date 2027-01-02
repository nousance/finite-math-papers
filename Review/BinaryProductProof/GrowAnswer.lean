module

public import Review.BinaryProductProof.GrowFive
public import Review.BinaryProductProof.SpanningMajority

@[expose] public section

/-! # The rank-six statements without an assumed table -/

noncomputable section
namespace SignProjection.Grow.Six

open Finset Spanning Spanning.Tables
open scoped Classical

/-- The listed value at `(a,b,q)`. -/
def value4 : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 0
  | e::T, a, b, q => if e.1 = a ∧ e.2.1 = b ∧ e.2.2.1 = q then e.2.2.2 else value4 T a b q

def key (e : ℕ × ℕ × ℕ × ℕ) : ℕ := 10000 * e.1 + 100 * e.2.1 + e.2.2.1

theorem keys_rise : (jointTable.map key).IsChain (· < ·) := by decide +kernel

theorem value4_eq {T : List (ℕ × ℕ × ℕ × ℕ)} (h : (T.map key).Pairwise (· < ·)) (a b q : ℕ) :
    jointEntry T a b q = value4 T a b q := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [List.map_cons, List.pairwise_cons] at h
    have d : jointEntry (e::T) a b q = (if e.1 = a ∧ e.2.1 = b ∧ e.2.2.1 = q then e.2.2.2 else 0) + jointEntry T a b q := by
      rw [jointEntry, List.map_cons, List.sum_cons]; rfl
    rw [d, value4]
    split_ifs with p
    · rw [jointEntry_zero, add_zero]
      intro f hf p'
      have := h.1 _ (List.mem_map_of_mem hf)
      rw [key, key, p.1, p.2.1, p.2.2, p'.1, p'.2.1, p'.2.2] at this
      exact lt_irrefl _ this
    · rw [zero_add, ih h.2]

theorem joint_five {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (q : ℕ) : J 5 a b q = value4 jointTable a b q := by
  rw [joint_table ha hb, value4_eq (List.isChain_iff_pairwise.mp keys_rise)]

theorem positions_five (i j : ℕ) : basics 5 i j ≠ 0 ↔ (i, j) ∈ stairs 5 [31, 23, 19, 17, 16, 13, 12] := by
  rw [table_five]; exact (positions i j).1

end SignProjection.Grow.Six
