module

public import Review.ExpansionProof.MarkedSum

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked

open Finset Function Core Partition Sixth.Triples
open scoped Classical

/-! # Degree range and coefficients of the transition polynomial -/

variable {d s a : ℕ}

theorem factor_pos (ha : 2 ≤ a) : 0 < factor a := by
  have h : (1 : ℝ) < 2 ^ (a-1) := one_lt_pow₀ (by norm_num) (by omega)
  unfold factor
  positivity

theorem coeff_eq_zero_of_lt (hs : s < d+2) : coeff d s = 0 := by
  rw [coeff_sum]
  refine sum_eq_zero fun a ha => ?_
  rw [mem_Icc] at ha
  have h₁ : (if a+1 ≤ s then alpha (d+1-a) (s-a-1) else 0) = 0 := by
    split
    · exact alpha_eq_zero_of_lt (by omega)
    · rfl
  have h₂ : (if a+2 ≤ s then alpha (d+1-a) (s-a-2) else 0) = 0 := by
    split
    · exact alpha_eq_zero_of_lt (by omega)
    · rfl
  rw [h₁, h₂, add_zero, mul_zero]

theorem coeff_eq_zero_of_gt (hs : 2*d+2 < s) : coeff d s = 0 := by
  rw [coeff_sum]
  refine sum_eq_zero fun a ha => ?_
  rw [mem_Icc] at ha
  rw [alpha_eq_zero_of_gt (by omega : 2*(d+1-a) < s-a-1),
    alpha_eq_zero_of_gt (by omega : 2*(d+1-a) < s-a-2)]
  simp

/-- At the lowest degree a single block contains every active label. -/
theorem coeff_bottom (hd : 1 ≤ d) :
    coeff d (d+2) = (2 : ℝ)^(d+1) * (2^d - 1) / (d+1).factorial := by
  rw [coeff_sum, sum_eq_single_of_mem (d+1) (mem_Icc.mpr (by omega))]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega),
      show d+2-(d+1)-1 = 0 by omega, Nat.sub_self, alpha_zero_zero, add_zero, mul_one,
      factor, Nat.add_sub_cancel]
  · intro a ha hn
    rw [mem_Icc] at ha
    rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show d+2-a-1 = d+1-a by omega, alpha_diag (by omega),
      alpha_eq_zero_of_lt (by omega), add_zero, mul_zero]

/-- At the highest degree the varying blocks are a distinguished pair and
a second pair. Every remaining block is also a pair. -/
theorem coeff_top (hd : 1 ≤ d) :
    coeff d (2*d+2) = 2 / ((d-1).factorial : ℝ) := by
  rw [coeff_sum, sum_eq_single_of_mem 2 (mem_Icc.mpr (by omega))]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega),
      alpha_eq_zero_of_gt (by omega : 2*(d+1-2) < 2*d+2-2-1),
      show 2*d+2-2-2 = 2*(d+1-2) by omega, alpha_top, show d+1-2 = d-1 by omega]
    norm_num [factor, Nat.factorial]
    ring
  · intro a ha hn
    rw [mem_Icc] at ha
    rw [alpha_eq_zero_of_gt (by omega : 2*(d+1-a) < 2*d+2-a-1),
      alpha_eq_zero_of_gt (by omega : 2*(d+1-a) < 2*d+2-a-2)]
    simp

/-- Below the top degree, choose the unique middle-label block size for
which all unmarked blocks can be pairs. -/
theorem coeff_pos (hd : 1 ≤ d) (hs : d+2 ≤ s) (hs' : s ≤ 2*d+2) : 0 < coeff d s := by
  rcases hs'.eq_or_lt with rfl|hlt
  · rw [coeff_top hd]
    positivity
  rw [coeff_sum]
  refine sum_pos' ?_ ?_
  · intro a ha
    refine mul_nonneg (factor_pos (mem_Icc.mp ha).1).le (add_nonneg ?_ ?_) <;>
      split <;> first | exact alpha_nonneg _ _ | exact le_rfl
  · let a := 2*d+3-s
    have ha : a ∈ Icc 2 (d+1) := mem_Icc.mpr (by dsimp [a]; omega)
    refine ⟨a, ha, mul_pos (factor_pos (mem_Icc.mp ha).1) (add_pos_of_pos_of_nonneg ?_ ?_)⟩
    · rw [ite_eq_left (by dsimp [a]; omega),
        show s-a-1 = 2*(d+1-a) by dsimp [a]; omega, alpha_top]
      positivity
    · split
      · exact alpha_nonneg _ _
      · exact le_rfl

theorem count_pos (hd : 1 ≤ d) (hs : d+2 ≤ s) (hs' : s ≤ 2*d+2) : 0 < count d s := by
  by_contra hn
  have hp := coeff_pos hd hs hs'
  simp [coeff, Nat.eq_zero_of_not_pos hn] at hp

theorem coeff_two_five : coeff 2 5 = 6 := by
  have h₀ : alpha 0 1 = 0 := alpha_eq_zero_of_gt (by decide)
  have h₁ : alpha 1 1 = 0 := alpha_diag (by decide)
  have h₂ : alpha 1 2 = 1 := by simpa using alpha_top 1
  rw [coeff_sum, show Icc 2 (2+1 : ℕ) = {2, 3} by decide]
  norm_num [factor, Nat.factorial, h₀, h₁, h₂, alpha_zero_zero]

theorem P_one (x : ℝ) : P 1 x = 2*x^3 + 2*x^4 := by
  have h₃ : coeff 1 3 = 2 := by norm_num [coeff_bottom (d := 1) (by decide), Nat.factorial]
  have h₄ : coeff 1 4 = 2 := by norm_num [coeff_top (d := 1) (by decide), Nat.factorial]
  norm_num [P, sum_range_succ, h₃, h₄]

theorem P_two (x : ℝ) : P 2 x = 4*x^4 + 6*x^5 + 2*x^6 := by
  have h₄ : coeff 2 4 = 4 := by norm_num [coeff_bottom (d := 2) (by decide), Nat.factorial]
  have h₆ : coeff 2 6 = 2 := by norm_num [coeff_top (d := 2) (by decide), Nat.factorial]
  norm_num [P, sum_range_succ, h₄, coeff_two_five, h₆]

end FiniteMath.Boundary.Expansion.Marked
end
