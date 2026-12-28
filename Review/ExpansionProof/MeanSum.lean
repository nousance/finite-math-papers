module

public import Review.ExpansionProof.MeanParity

@[expose] public section

/-! # A weighted sum over visible parity classes -/

noncomputable section
namespace FiniteMath.Boundary

open Finset
open scoped Classical

namespace Mean

variable {m : ℕ} {Ω : Type*}

private theorem expand_row (M : ZMatrix m (m + 1)) (B : ℝ) (μ : Ω → ℝ)
    (A : Ω → ZMatrix m (m + 1)) (E : Ω → Prop) [DecidablePred E] (x : Ω)
    (hpar : μ x ≠ 0 → ∀ v : Fin m → ℤ, kills 2 v (A x) ↔ kills 2 v M) :
    μ x * (if E x then (Y B (A x) : ℝ) / K₂ (A x) else 0) =
      (∑ q ∈ Icc 1 ⌊B⌋₊, ∑ v ∈ candidates q M,
        if E x ∧ kills q (liftRow v) (A x) then μ x else 0) / K₂ M := by
  by_cases hm : μ x = 0
  · simp [hm]
  by_cases hx : E x
  · rw [ite_eq_left hx, K₂_eq (hpar hm), ← mul_div_assoc]
    congr 1
    unfold Y
    rw [Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [annRows_eq_filter (hpar hm), ← sum_boole, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : kills q (liftRow v) (A x) <;> simp [hx, hv]
  · simp [hx]

/-- Charge each deterministic candidate on the original weighted space.
The map A only needs to have the specified parity kernel on nonzero weights.
The event E is inside each probability, so no conditioning on E is needed. -/
theorem count_mean_le [Fintype Ω] (M : ZMatrix m (m + 1)) (B C : ℝ) (μ : Ω → ℝ)
    (A : Ω → ZMatrix m (m + 1)) (E : Ω → Prop) [DecidablePred E] (hC : 0 ≤ C)
    (hpar : ∀ x, μ x ≠ 0 → ∀ v : Fin m → ℤ, kills 2 v (A x) ↔ kills 2 v M)
    (hcase : ∀ q ∈ Icc 1 ⌊B⌋₊, ∀ v : Fin m → ℤ, primitive q v →
      (∑ x, if E x ∧ kills q v (A x) then μ x else 0) ≤
        ((if Even q then 2 else 1 : ℝ) / (q : ℝ)) ^ (m + 1) * C) :
    (∑ x, μ x * (if E x then (Y B (A x) : ℝ) / K₂ (A x) else 0)) ≤
      (∑ q ∈ Icc 1 ⌊B⌋₊, 2 / (q : ℝ)) * C := by
  simp_rw [fun x => expand_row M B μ A E x (hpar x)]
  rw [← sum_div]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (K₂_pos M))).mpr
  rw [sum_comm, sum_mul, sum_mul]
  refine sum_le_sum fun q hq => ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _v ∈ candidates q M, ((if Even q then 2 else 1 : ℝ) / (q : ℝ)) ^ (m + 1) * C :=
      sum_le_sum fun v hv => hcase q hq _ (mem_candidates.mp hv).1
    _ = ((candidates q M).card : ℝ) *
        ((if Even q then 2 else 1 : ℝ) / (q : ℝ)) ^ (m + 1) * C := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ 2 / (q : ℝ) * K₂ M * C :=
      mul_le_mul_of_nonneg_right (weighted_card M (mem_Icc.mp hq).1) hC
    _ = _ := mul_right_comm _ _ _

end Mean

end FiniteMath.Boundary
end
