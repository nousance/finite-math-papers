module

public import Review.ExpansionProof.SixthWeight
public import Review.ExpansionProof.ClassDefs

@[expose] public section

/-! # Evaluating the two layers of the sign incidence sum

The hypotheses below separate the combinatorial counts on a fixed support
from placement on all coordinates. All sums are over actual subspaces.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Sixth

open Finset
open scoped Classical

/-- Geometry needed to evaluate the incidence sum at cutoff 1/8. -/
structure Counts : Prop where
  place : ∀ (m : ℕ) (f : ℝ → ℝ),
    (∑ V ∈ planes m 2, f (fair V)) =
      ∑ s ∈ range (m+1), (m.choose s : ℝ) * ∑ V ∈ fullPlanes s, f (fair V)
  classes : ∀ (s : ℕ) (f : ℝ → ℝ),
    (∑ V ∈ (fullPlanes s).filter (fun V => fair V ≠ 1/8 ∨ (s ≠ 6 ∧ s ≠ 7)), f (fair V)) =
      classWeight s f
  six : ((fullPlanes 6).filter (fun V => fair V = 1/8)).card = 3840
  seven : ((fullPlanes 7).filter (fun V => fair V = 1/8)).card = 3360
  triples : ∀ (m : ℕ) (f : ℕ → ℝ),
    (∑ V ∈ planes m 3, f (predCount V)) =
      (8 : ℝ) * m.choose 4 * f 7 + 80 * m.choose 5 * f 10 + 120 * m.choose 6 * f 13

/-- Terms strictly above base 1/8 for the two orientations together. -/
def fiveTerms (n : ℕ) : ℝ :=
  (24 * (n.choose 4 : ℝ) + 8 * n.choose 3) * (1/4) ^ n +
  (480 * (n.choose 6 : ℝ) + 320 * n.choose 5) * (3/16) ^ n +
  (3584 * (n.choose 8 : ℝ) + 2688 * n.choose 7 + 960 * n.choose 6) * (5/32) ^ n +
  (4480 * (n.choose 8 : ℝ) + 8960 * n.choose 7) * (9/64) ^ n +
  (23040 * (n.choose 10 : ℝ) + 18432 * n.choose 9) * (35/256) ^ n

/-- Coefficient of base 1/8. The tail uses e = 1 and the point uses e = 0. -/
def sixthCoeff (n : ℕ) (e : ℝ) : ℝ :=
  53760 * (n.choose 8 : ℝ) + 6720 * n.choose 7 + (4560 + 240 * e) * n.choose 6 -
    (1600 - 160 * e) * n.choose 5 - (112 - 16 * e) * n.choose 4

def sixTerms (n : ℕ) (e : ℝ) : ℝ :=
  fiveTerms n + sixthCoeff n e * (1/8) ^ n

private theorem choose_sum (m k : ℕ) (a : ℝ) :
    (∑ s ∈ range (m+1), (m.choose s : ℝ) * (if s = k then a else 0)) =
      (m.choose k : ℝ) * a := by
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_range]
  split
  · rfl
  · next h => simp [Nat.choose_eq_zero_of_lt (show m < k by omega)]

theorem Counts.full_sum (h : Counts) (s : ℕ) (f : ℝ → ℝ) :
    (∑ V ∈ fullPlanes s, f (fair V)) = classWeight s f +
      (if s = 6 then 3840 * f (1/8) else 0) + (if s = 7 then 3360 * f (1/8) else 0) := by
  rw [← h.classes, add_assoc, ← sum_filter_add_sum_filter_not (fullPlanes s)
    (fun V => fair V ≠ 1/8 ∨ (s ≠ 6 ∧ s ≠ 7)) (fun V => f (fair V))]
  congr 1
  by_cases h6 : s = 6
  · subst s
    simp only [ne_eq, not_true_eq_false, false_and, or_false, not_not]
    rw [sum_eq_card_nsmul (b := f (1/8)) (fun V hV =>
      congrArg f (mem_filter.mp hV).2), nsmul_eq_mul, h.six]
    norm_num
  by_cases h7 : s = 7
  · subst s
    simp only [ne_eq, not_true_eq_false, and_false, or_false, not_not]
    rw [sum_eq_card_nsmul (b := f (1/8)) (fun V hV =>
      congrArg f (mem_filter.mp hV).2), nsmul_eq_mul, h.seven]
    norm_num
  simp [h6, h7]

/-- Unweighted sum of all two-dimensional relation spaces, on one side. -/
theorem Counts.two_sum (h : Counts) (m : ℕ) (f : ℝ → ℝ) :
    (∑ V ∈ planes m 2, f (fair V)) =
      (m.choose 3 : ℝ) * (4 * f (1/4)) +
      m.choose 4 * (12 * f (1/4)) +
      m.choose 5 * (160 * f (3/16)) +
      m.choose 6 * (240 * f (3/16) + 480 * f (5/32) + 3840 * f (1/8)) +
      m.choose 7 * (1344 * f (5/32) + 4480 * f (9/64) + 3360 * f (1/8)) +
      m.choose 8 * (1792 * f (5/32) + 2240 * f (9/64) + 26880 * f (1/8)) +
      m.choose 9 * (9216 * f (35/256)) +
      m.choose 10 * (11520 * f (35/256)) := by
  rw [h.place]
  simp only [h.full_sum, classWeight, mul_add, sum_add_distrib, choose_sum]
  ring

/-- Adding the two orientations produces all six polynomials, including
the negative intersection corrections on four, five and six labels. -/
theorem Counts.both_sides (h : Counts) (n : ℕ) (e : ℝ) :
    2 * oneSide n n e = sixTerms n e := by
  rw [oneSide, h.two_sum n (fun p => p ^ n),
    h.triples n (fun r => (e - r) * (1/8 : ℝ) ^ n), sixTerms, fiveTerms, sixthCoeff]
  push_cast
  ring

theorem Counts.sides_tail (h : Counts) (n : ℕ) :
    sides false (1/8) n n 2 2 0 0 = sixTerms n 1 := by
  rw [sides, show pos 0 0 = 1/2 by norm_num [pos], show neg 0 0 = 1/2 by norm_num [neg],
    Z_tail, ← two_mul, h.both_sides]

theorem Counts.sides_point (h : Counts) (n : ℕ) :
    sides false (1/8) n n 2 2 0 0 - sides false (1/8) n n 3 3 0 0 = sixTerms n 0 := by
  rw [sides, sides, show pos 0 0 = 1/2 by norm_num [pos],
    show neg 0 0 = 1/2 by norm_num [neg], ← two_mul, ← two_mul, ← mul_sub,
    Z_point, h.both_sides]

end FiniteMath.Boundary.Expansion.Sixth
end
