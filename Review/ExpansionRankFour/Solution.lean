module

public import Review.ExpansionProof.LinkRankReview

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Verification.RankFour

open Filter Finset Topology
open scoped Classical Matrix

/-- Each compressed board has the same number of labelled realizations. -/
theorem compression (m n d a b : ℕ) (hd : 0 < d) :
    sector m n d a b = blocks m a * blocks n b * sector a b d a b := by
  rw [sector_eq, sector_eq]
  exact Links.Fiber.compress m n d a b hd

#print axioms compression

/-- Sum over type counts to recover the total at any positive rank. -/
theorem all_types (m n d : ℕ) (hd : 0 < d) :
    count m n d (fun _ => True) =
      ∑ a ∈ range (m+1), ∑ b ∈ range (n+1),
        blocks m a * blocks n b * sector a b d a b := by
  simp only [← compression _ _ d _ _ hd]
  simp only [sector, count, card_filter, and_true]
  conv_rhs =>
    enter [2, a]
    rw [sum_comm]
  rw [sum_comm (s := range (m+1))]
  refine sum_congr rfl fun x _ => ?_
  let A := board x
  have hr : types A ∈ range (m+1) := by
    rw [mem_range, types_eq]
    exact Nat.lt_succ_of_le (Expansion.Lift.numClasses_le _)
  have hc : types Aᵀ ∈ range (n+1) := by
    rw [mem_range, types_eq]
    exact Nat.lt_succ_of_le (Expansion.Lift.numClasses_le _)
  rw [sum_eq_single_of_mem (types A) hr, sum_eq_single_of_mem (types Aᵀ) hc]
  · simp [A]
  · intro b _ hb
    exact ite_eq_right fun h => hb h.2.2.symm
  · intro a _ ha
    exact sum_eq_zero fun _ _ => ite_eq_right fun h => ha h.2.1.symm

#print axioms all_types

/-- The first exception to coverage by a signed partition on one side
has one of exactly three reduced shapes. -/
theorem shapes (m n : ℕ) (x : Fin m → Fin n → Bool) (hr : (board x).rank = 4)
    (ha : 4 < types (board x)) (hb : 4 < types (board x)ᵀ) :
    (types (board x) = 5 ∧ types (board x)ᵀ = 5) ∨
    (types (board x) = 5 ∧ types (board x)ᵀ = 6) ∨
    (types (board x) = 6 ∧ types (board x)ᵀ = 5) := by
  simp only [types_eq] at ha hb ⊢
  exact Links.Fiber.rank_four_shapes x hr ha hb

#print axioms shapes

/-- There are forty signed four-term equations and six projective
column types per equation. The falling factorial is zero for b > 6. -/
theorem five_rows (b : ℕ) (hb : 5 ≤ b) :
    sector 5 b 4 5 b = 40 * (2^b * Nat.descFactorial 6 b) := by
  rw [sector_eq]
  exact Links.Fiber.reduced_five b hb

#print axioms five_rows

/-- Exact number with more types than the rank on both sides. -/
theorem missed (m n : ℕ) : outside m n 4 = fourth m n := by
  rw [outside_eq]
  exact Links.Fiber.fourth_count m n

#print axioms missed

/-- Full rank-four formula, with overlap moved to the left. -/
theorem rank_four (m n : ℕ) (hm : 4 ≤ m) (hn : 4 ≤ n) :
    count m n 4 (fun _ => True) + blocks m 4 * blocks n 4 * fullCount 4 4 =
      blocks m 4 * fullCount 4 n + blocks n 4 * fullCount 4 m + fourth m n := by
  simp only [full_eq]
  exact Links.Fiber.rank_four_count hm hn

#print axioms rank_four

/-- Counts of the first exceptions for three small rectangles. -/
theorem examples :
    outside 5 5 4 = 921600 ∧ outside 5 6 4 = 29491200 ∧ outside 6 6 4 = 940032000 := by
  rw [missed, missed, missed]
  unfold fourth blocks
  decide

#print axioms examples

end FiniteMath.Boundary.Verification.RankFour
end
