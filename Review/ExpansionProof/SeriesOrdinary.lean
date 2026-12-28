module

public import Review.ExpansionProof.SeriesBlocks

@[expose] public section

/-!
# The exponential formula for ordinary blocks

The recurrence singles out one of the `k+1` blocks. Its defect `a`
is positive, and the remaining labelled set has size `t-a+k`. The
coefficient identity below applies to any array satisfying this
recurrence and the zero-block boundary conditions.
-/

noncomputable section
namespace FiniteMath.Boundary.Expansion.Marked.Series

open Finset Polynomial
open scoped Classical

variable (A : ℕ → ℕ → ℝ) (hzero : A 0 0 = 1) (hdiag : ∀ {t}, 0 < t → A t t = 0)
  (hstep : ∀ t k : ℕ, ((k+1 : ℕ) : ℝ) * A t (t+k+1) =
    ∑ a ∈ Icc 1 t, (2 : ℝ)^a / (a+1).factorial * A (t-a) (t-a+k))

include hzero hdiag hstep

/-- Exactly `k` ordinary blocks and total defect `t` use `t+k` labels. -/
theorem ordinary_power (k t : ℕ) :
    C ((k.factorial : ℝ)⁻¹) * power ordinary k t = C (A t (t+k)) * X^(t+k) := by
  induction k generalizing t with
  | zero =>
    by_cases ht : t = 0
    · simp [ht,power,unit,hzero]
    · simp [power,unit,ht,hdiag (Nat.pos_of_ne_zero ht)]
  | succ k ih =>
    have he : C ((k.factorial : ℝ)⁻¹) * multiply ordinary (power ordinary k) t =
        C (((k+1 : ℕ) : ℝ) * A t (t+k+1)) * X^(t+k+1) := by
      rw [multiply_from ordinary _ 1 (by simp),hstep t k,map_sum,mul_sum,sum_mul]
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨ha,hat⟩ := mem_Icc.mp ha
      rw [mul_left_comm _ (ordinary a),ih,ordinary_pos a ha,map_mul]
      rw [show (X : ℝ[X]) ^ (t+k+1) = X^(a+1) * X^(t-a+k) by
        rw [← pow_add,show a+1+(t-a+k) = t+k+1 by omega]]
      ring
    rw [power,Nat.factorial_succ,Nat.cast_mul,mul_inv,map_mul,mul_assoc,he,map_mul,
      ← mul_assoc,← mul_assoc,← C_mul,inv_mul_cancel₀ (by positivity),map_one,one_mul]
    rfl

/-- Extraction in both variables from the formal exponential. -/
theorem unmarked_coeff (hlo : ∀ {s t}, s < t → A t s = 0)
    (hhi : ∀ {s t}, 2*t < s → A t s = 0) (t s : ℕ) :
    (unmarked t).coeff s = A t s := by
  rw [unmarked,exponential,finsetSum_coeff]
  simp only [ordinary_power A hzero hdiag hstep,coeff_C_mul_X_pow]
  by_cases h : t ≤ s ∧ s ≤ 2*t
  · rw [sum_eq_single_of_mem (s-t) (mem_range.mpr (by omega)),Nat.add_sub_of_le h.1]
    · simp
    · intro r _ hr
      simp [show s ≠ t+r by omega]
  have hz : A t s = 0 := by
    by_cases hst : s < t
    · exact hlo hst
    · exact hhi (by omega)
  rw [hz]
  apply sum_eq_zero
  intro r hr
  rw [mem_range] at hr
  simp [show s ≠ t+r by omega]

end FiniteMath.Boundary.Expansion.Marked.Series
end
