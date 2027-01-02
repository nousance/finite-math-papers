module

public import Review.NearFair.CopyRelative

@[expose] public section

namespace NearFair
open Finset
noncomputable section

/-- A bound uniform in the parameter absorbs finitely many small dimensions
into one constant. This does not assume compactness or continuity. -/
theorem uniformize_geometric_error (G : ℕ → ℝ → ℝ) (P : ℝ → Prop)
    (B : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n p, P p → |G n p| ≤ B n) (N : ℕ)
    (heventual : ∀ n, N ≤ n → ∀ p, P p → |G n p| ≤ a ^ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p, P p → |G n p| ≤ C * a ^ n := by
  let C := 1 + ∑ i ∈ range N, B i / a ^ i
  have hsum : 0 ≤ ∑ i ∈ range N, B i / a ^ i :=
    sum_nonneg fun i _ => div_nonneg (hB i) (pow_nonneg ha.le i)
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C, by linarith, ?_⟩
  intro n p hp
  by_cases hn : N ≤ n
  · exact (heventual n hn p hp).trans
      (by nlinarith [pow_pos ha n])
  · have hm : n ∈ range N := mem_range.mpr (by omega)
    have hs : B n / a ^ n ≤ ∑ i ∈ range N, B i / a ^ i :=
      single_le_sum (fun i _ => div_nonneg (hB i) (pow_nonneg ha.le i)) hm
    have hsC : B n / a ^ n ≤ C := by dsimp [C]; linarith
    exact (hbound n p hp).trans ((div_le_iff₀ (pow_pos ha n)).mp hsC)

end
end NearFair
