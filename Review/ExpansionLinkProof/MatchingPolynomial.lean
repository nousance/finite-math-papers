module

public import Review.ExpansionLinkProof.MatchingCount

@[expose] public section

/-! # The two highest coefficients of the full count -/

noncomputable section
namespace FiniteMath.Verification.ExpansionLinkMatching

open Finset Polynomial
open FiniteMath.Boundary FiniteMath.Boundary.Expansion

theorem falling_next (s : ℕ) :
    (descPochhammer ℚ (s+1)).coeff s = -((s:ℚ) * (s+1) / 2) := by
  have h (n : ℕ) : (descPochhammer ℚ n).nextCoeff = -((n:ℚ) * (n-1) / 2) := by
    induction n with
    | zero => simp [nextCoeff]
    | succ n ih =>
      have hX : (X - (n : ℚ[X])) = X - C (n:ℚ) := by simp
      rw [descPochhammer_succ_right, hX,
        (monic_descPochhammer ℚ n).nextCoeff_mul (monic_X_sub_C _), ih, nextCoeff_X_sub_C]
      push_cast
      ring
  have h' := h (s+1)
  rw [nextCoeff_of_natDegree_pos (by rw [descPochhammer_natDegree]; omega),
    descPochhammer_natDegree, Nat.add_sub_cancel] at h'
  rw [h']
  push_cast
  ring

theorem falling_top (s : ℕ) : (descPochhammer ℚ s).coeff s = 1 := by
  have h := monic_descPochhammer ℚ s
  rwa [Monic, leadingCoeff, descPochhammer_natDegree] at h

theorem falling_high {s j : ℕ} (h : s < j) : (descPochhammer ℚ s).coeff j = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree])

/-- The full count in the basis of falling factorials. -/
def total (k : ℕ) : ℚ[X] :=
  ∑ s ∈ range (2*k+1), C ((Partition.aCoeff k s : ℚ) / s.factorial) * descPochhammer ℚ s

theorem total_eval (k m : ℕ) (h : k ≤ m) :
    (total k).eval (m:ℚ) = 2^k * Nat.stirlingSecond m (m-k) := by
  have hA := Partition.A_choose k m
  rw [Partition.A, ite_eq_left h] at hA
  have hA' : (2:ℚ)^k * Nat.stirlingSecond m (m-k) =
      ∑ s ∈ range (2*k+1), (m.choose s : ℚ) * Partition.aCoeff k s := by exact_mod_cast hA
  rw [hA', total, eval_finsetSum]
  refine sum_congr rfl fun s _ => ?_
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have : (s.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem total_coeff (k j : ℕ) : (total k).coeff j =
    ∑ s ∈ range (2*k+1), (Partition.aCoeff k s : ℚ) / s.factorial * (descPochhammer ℚ s).coeff j := by
  simp only [total, finsetSum_coeff, coeff_C_mul]

theorem top_coeff (k : ℕ) : (Partition.aCoeff k (2*k) : ℚ) / (2*k).factorial = 1 / k.factorial := by
  have h : (k.factorial : ℚ) * Partition.aCoeff k (2*k) = (2*k).factorial := by
    exact_mod_cast Partition.aCoeff_top k
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((2*k).factorial : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff h2 h1]
  linarith

theorem total_top (k : ℕ) : (total k).coeff (2*k) = 1 / k.factorial := by
  rw [total_coeff, sum_range_succ, sum_eq_zero fun s hs => by
    rw [falling_high (mem_range.mp hs), mul_zero], zero_add, falling_top, mul_one, top_coeff]

theorem total_degree (k : ℕ) : (total k).natDegree = 2*k := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [total_coeff]
    refine sum_eq_zero fun s hs => ?_
    rw [falling_high (by have := mem_range.mp hs; omega), mul_zero]
  · rw [total_top]
    positivity

theorem total_next {k : ℕ} (hk : 2 ≤ k) :
    (total k).coeff (2*k-1) = 2 / (3 * (k-2).factorial) - k * (2*k-1) / k.factorial := by
  obtain ⟨r, hr⟩ : ∃ r, 2*k = r+1 := ⟨2*k-1, by omega⟩
  have hr' : 2*k-1 = r := by omega
  have hq : (2:ℚ)*k = r+1 := by exact_mod_cast hr
  have ht := top_coeff k
  have hn : (3 * (k-2).factorial * Partition.aCoeff k r : ℚ) = 2 * r.factorial := by
    have := Links.aCoeff_next hk
    rw [hr'] at this
    exact_mod_cast this
  rw [hr] at ht
  rw [hr', total_coeff, hr, sum_range_succ, sum_range_succ, sum_eq_zero fun s hs => by
    rw [falling_high (mem_range.mp hs), mul_zero], zero_add, falling_top, falling_next, ht]
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((k-2).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (r.factorial : ℚ) ≠ 0 := by positivity
  have h4 : (Partition.aCoeff k r : ℚ) / r.factorial = 2 / (3 * (k-2).factorial) := by
    rw [div_eq_div_iff h3 (by positivity)]
    linarith
  have hr2 : (r:ℚ) = 2*k - 1 := by linarith
  rw [h4, hr2]
  ring

end FiniteMath.Verification.ExpansionLinkMatching
end
