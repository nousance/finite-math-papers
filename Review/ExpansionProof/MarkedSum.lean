module

public import Review.ExpansionProof.MarkedCount

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked

open Finset Function Core Partition Sixth.Triples
open scoped Classical

/-! # The marked-block sum

At total marked defect a, one middle label uses a+1 labels and the pair
with a split block uses a+2. Both give exactly the same factorial factor.
The remaining labels support arbitrary unmarked signed systems.
-/

theorem middle_scale (a : ℕ) : ordinary a * middle (a+1) = factor a := by
  have h : 1 ≤ (2 : ℕ)^(a-1) := Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ)^(a-1))
  rw [ordinary, middle, factor, show a+1-2 = a-1 by omega, Nat.cast_mul, Nat.cast_sub h,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul]
  field_simp

theorem split_scale (a : ℕ) : ordinary a * split (a+1) = factor (a+1) := by
  have h : 2 ≤ (2 : ℕ)^(a+1) := by
    rw [pow_succ']
    have : 0 < (2 : ℕ)^a := by positivity
    omega
  rw [ordinary, split, factor, Nat.cast_sub h, Nat.cast_pow, Nat.cast_ofNat,
    Nat.add_sub_cancel, pow_succ]
  ring

theorem middle_stat (d s : ℕ) :
    stat (d+1) s (mark middle unitWeight) =
      ∑ a ∈ Icc 2 (d+1), factor a *
        (if a+1 ≤ s then alpha (d+1-a) (s-a-1) else 0) := by
  rw [stat_mark]
  have hsub : Icc 2 (d+1) ⊆ Icc 1 (d+1) := by
    intro a ha
    rw [mem_Icc] at ha ⊢
    omega
  rw [← sum_subset hsub (by
    intro a ha hn
    rw [mem_Icc] at ha hn
    have : a = 1 := by omega
    subst a
    norm_num [middle])]
  refine sum_congr rfl fun a _ => ?_
  rw [middle_scale, alpha_eq_stat]
  split <;> simp

theorem pair_stat (d s : ℕ) (F : Statistic) :
    stat (d+1) s (mark pair F) = if 2 ≤ s then stat d (s-2) F else 0 := by
  rw [stat_mark, sum_eq_single 1]
  · norm_num [ordinary, pair, Nat.factorial, Nat.sub_sub]
  · intro a _ ha
    have hn : a+1 ≠ 2 := by omega
    simp [pair, hn]
  · simp

theorem two_blocks_stat (d s : ℕ) :
    stat (d+1) s (mark pair (mark split unitWeight)) =
      ∑ a ∈ Icc 2 (d+1), factor a *
        (if a+2 ≤ s then alpha (d+1-a) (s-a-2) else 0) := by
  rw [pair_stat]
  by_cases hs : 2 ≤ s
  · rw [ite_eq_left hs, stat_mark]
    refine sum_bij (fun a _ => a+1) ?_ ?_ ?_ ?_
    · intro a ha
      rw [mem_Icc] at ha ⊢
      omega
    · exact fun _ _ _ _ he => Nat.add_right_cancel he
    · intro a ha
      rw [mem_Icc] at ha
      exact ⟨a-1, mem_Icc.mpr (by omega), by omega⟩
    · intro a _
      rw [split_scale, alpha_eq_stat, show d+1-(a+1) = d-a by omega,
        show s-2-a-1 = s-(a+1)-2 by omega]
      split_ifs <;> first | rfl | omega | simp
  · rw [ite_eq_right hs]
    symm
    exact sum_eq_zero fun a _ => by rw [ite_eq_right (by omega), mul_zero]

/-- The coefficient at an arbitrary active support, including coefficients
outside the support interval where the label guards make the count zero. -/
theorem coeff_sum (d s : ℕ) :
    coeff d s = ∑ a ∈ Icc 2 (d+1), factor a *
      ((if a+1 ≤ s then alpha (d+1-a) (s-a-1) else 0) +
       (if a+2 ≤ s then alpha (d+1-a) (s-a-2) else 0)) := by
  rw [coeff_eq_stat, markedWeight_eq, stat_add, middle_stat, two_blocks_stat, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (mul_add ..).symm

end FiniteMath.Boundary.Expansion.Marked
end
