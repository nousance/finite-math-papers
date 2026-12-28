module

public import Review.ExpansionProof.LinkTopNext

@[expose] public section

/-! # The two highest support degrees in the family of fair maximizers -/

noncomputable section
namespace FiniteMath.Boundary.Links

open Finset Filter Topology Expansion
open scoped Classical

variable {k s : ℕ}

/-- Choose the active labels, then a fully active system on them. -/
theorem card_family_support (m k s : ℕ) :
    ((Partition.family m k).filter fun V => (active V).card = s).card =
      m.choose s * Partition.aCoeff k s := by
  simpa [Partition.aCoeff] using Partition.sum_active m k s (fun _ => 1)

theorem card_max_support (m k : ℕ) :
    ((Partition.family m k).filter fun V => (active V).card = 2*k).card *
      k.factorial = m.descFactorial (2*k) := by
  rw [card_family_support, mul_assoc, mul_comm _ k.factorial, Partition.aCoeff_top,
    Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

theorem card_below_max (m k : ℕ) :
    ((Partition.family m k).filter fun V => (active V).card ≠ 2*k).card =
      ∑ s ∈ range (2*k), m.choose s * Partition.aCoeff k s := by
  have h := card_filter_add_card_filter_not (s := Partition.family m k)
    (fun V => (active V).card = 2*k)
  rw [card_family_support, Partition.card_family, Partition.A_choose, sum_range_succ,
    add_comm] at h
  exact Nat.add_right_cancel h

theorem support_sum_bound (m k : ℕ) (hm : 0 < m) :
    (∑ s ∈ range (2*k), m.choose s * Partition.aCoeff k s) ≤
      (∑ s ∈ range (2*k), Partition.aCoeff k s) * m^(2*k-1) := by
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ ((Nat.choose_le_pow m s).trans
    (Nat.pow_le_pow_right hm (by have := mem_range.mp hs; omega)))

theorem family_limit (k : ℕ) :
    Tendsto (fun m : ℕ => ((Partition.family m k).card : ℝ) / (m : ℝ)^(2*k))
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  simpa only [Partition.card_family] using Partition.A_limit k

/-- The top nonzero term of a truncated support sum controls its limit. -/
theorem support_sum_limit (k s : ℕ) :
    Tendsto (fun m : ℕ =>
      ((∑ i ∈ range (s+1), m.choose i * Partition.aCoeff k i : ℕ) : ℝ) / (m : ℝ)^s)
      atTop (𝓝 ((1 / (s.factorial : ℝ)) * Partition.aCoeff k s)) := by
  have h := (Partition.lower_sum (le_refl s) (Partition.aCoeff k)).add
    ((Partition.leading_choose s).mul_const (Partition.aCoeff k s : ℝ))
  simpa only [sum_range_succ, Nat.cast_add, Nat.cast_mul, add_div, div_mul_eq_mul_div,
    zero_add] using h

theorem support_sum_sharp (hk : 2 ≤ k) :
    Tendsto (fun m : ℕ =>
      ((∑ s ∈ range (2*k), m.choose s * Partition.aCoeff k s : ℕ) : ℝ) / (m : ℝ)^(2*k-1))
      atTop (𝓝 (2 / (3 * ((k-2).factorial : ℝ)))) := by
  have h := support_sum_limit k (2*k-1)
  have hc : 3 * ((k-2).factorial : ℝ) * Partition.aCoeff k (2*k-1) =
      2 * ((2*k-1).factorial : ℝ) := by exact_mod_cast aCoeff_next hk
  have he : (1 / ((2*k-1).factorial : ℝ)) * Partition.aCoeff k (2*k-1) =
      2 / (3 * ((k-2).factorial : ℝ)) := by
    field_simp
    linarith
  rwa [he, Nat.sub_add_cancel (show 1 ≤ 2*k by omega)] at h

theorem support_sum_zero (hk : k ≤ 1) (m : ℕ) :
    (∑ s ∈ range (2*k), m.choose s * Partition.aCoeff k s) = 0 := by
  refine sum_eq_zero fun s hs => ?_
  have hsk : s ≤ k := by have := mem_range.mp hs; omega
  have h : Partition.family s k = ∅ := by
    rcases lt_or_eq_of_le hsk with hlt | heq
    · exact Partition.family_empty hlt
    · have hk1 : k = 1 := by have := mem_range.mp hs; omega
      subst s k
      rw [← card_eq_zero, Partition.card_family]
      decide
  simp [Partition.aCoeff, Partition.fullFamily, h]

end FiniteMath.Boundary.Links
end
