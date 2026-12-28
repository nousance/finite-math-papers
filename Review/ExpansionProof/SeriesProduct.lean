module

public import Review.ExpansionProof.SeriesOrdinary

@[expose] public section

/-!
# Marking the two distinguished configurations

The marked factor is the sum of a block with one middle position and
a pair accompanied by a block split between its endpoints. Multiplying
by the ordinary exponential and extracting both degrees gives a finite
convolution, which vanishes outside the transition polynomial's range.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked.Series

open Finset Polynomial
open scoped Classical

/-- Choose the unique middle position and an unordered nontrivial split
of the remaining labels. -/
def middle : ZSeries := fun a =>
  C (((a+1 : ℕ) : ℝ) * (2^(a-1) - 1)) * ordinary a

/-- An ordered nontrivial split of a block of size `a+1`. -/
def splitBlock : ZSeries := fun a => C ((2:ℝ)^(a+1) - 2) * ordinary a

theorem middle_apply (a : ℕ) : middle a = C (factor a) * X^(a+1) := by
  cases a with
  | zero => norm_num [middle,factor]
  | succ a =>
    rw [middle,ordinary_pos _ (by omega),← mul_assoc,← C_mul,← middle_factor]
    congr 2
    push_cast
    ring

theorem pair_apply (a : ℕ) :
    multiply (linear (ordinary 1)) splitBlock a = C (factor a) * X^(a+2) := by
  cases a with
  | zero => norm_num [linear_multiply_zero,factor]
  | succ a =>
    rw [linear_multiply_succ,splitBlock]
    cases a with
    | zero => norm_num [factor]
    | succ a =>
      rw [ordinary_pos 1 le_rfl,ordinary_pos (a+1) (by omega),
        ← split_factor (by omega : 2 ≤ a+1+1),Nat.add_sub_cancel,C_mul,C_mul,pow_one]
      ring

/-- The two explicit marked contributions give exactly the squared
exponential factor, including the two missing low degrees. -/
theorem marked_decomposition :
    marked = middle + multiply (linear (ordinary 1)) splitBlock := by
  funext a
  rw [Pi.add_apply,middle_apply,pair_apply,marked_apply,mul_add]

theorem transition_coeff (t s : ℕ) :
    (transition t).coeff s =
      ∑ a ∈ Icc 2 t, factor a *
        ((if a+1 ≤ s then (unmarked (t-a)).coeff (s-a-1) else 0) +
          (if a+2 ≤ s then (unmarked (t-a)).coeff (s-a-2) else 0)) := by
  have hz (a : ℕ) (h : a < 2) : marked a = 0 := by interval_cases a <;> simp
  rw [transition,multiply_from marked _ 2 hz,finsetSum_coeff]
  refine sum_congr rfl fun a _ => ?_
  rw [marked_apply,mul_assoc,coeff_C_mul,add_mul,coeff_add,coeff_X_pow_mul',
    coeff_X_pow_mul',Nat.sub_sub,Nat.sub_sub]

/-- A term of total defect `d+1` uses between `d+2` and `2d+2` labels. -/
theorem transition_outside
    (hlo : ∀ {s t}, s < t → (unmarked t).coeff s = 0)
    (hhi : ∀ {s t}, 2*t < s → (unmarked t).coeff s = 0)
    {d s : ℕ} (hs : s < d+2 ∨ 2*d+2 < s) :
    (transition (d+1)).coeff s = 0 := by
  rw [transition_coeff]
  refine sum_eq_zero fun a ha => ?_
  obtain ⟨ha,hb⟩ := mem_Icc.mp ha
  have hz (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 2) :
      (if a+j ≤ s then (unmarked (d+1-a)).coeff (s-a-j) else 0) = 0 := by
    split
    · rcases hs with h|h
      · exact hlo (by omega)
      · exact hhi (by omega)
    · rfl
  rw [hz 1 le_rfl (by decide),hz 2 (by decide) le_rfl,zero_add,mul_zero]

theorem transition_as_sum
    (hlo : ∀ {s t}, s < t → (unmarked t).coeff s = 0)
    (hhi : ∀ {s t}, 2*t < s → (unmarked t).coeff s = 0) (d : ℕ) :
    transition (d+1) = ∑ i ∈ range (d+1),
      C ((transition (d+1)).coeff (d+2+i)) * X^(d+2+i) := by
  ext s
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hs : s < d+2 ∨ 2*d+2 < s
  · rw [transition_outside hlo hhi hs]
    symm
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    simp [show s ≠ d+2+i by omega]
  rw [sum_eq_single_of_mem (s-(d+2)) (mem_range.mpr (by omega)),
    Nat.add_sub_of_le (show d+2 ≤ s by omega)]
  · simp
  · intro i _ hi
    simp [show s ≠ d+2+i by omega]

end FiniteMath.Boundary.Expansion.Marked.Series
end
