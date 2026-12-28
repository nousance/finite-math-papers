module

public import FiniteMath.ExactWalk.EqualityConverse
public import FiniteMath.ExactWalk.EqualityRestore
public import FiniteMath.ExactWalk.EqualityStep

@[expose] public section

/-!
# All extremizers of the sparse relative comparison

For positive p up to 1/32, equality holds precisely at the zero target
with disjoint pairs of equal or opposite columns, independent from pair
to pair, and any number of further zero columns.

The strict lower endpoint matters. At p = 0, a single nonzero column
already attains equality at either of its two possible targets.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I N : Type} [Fintype I] [Fintype N] {p : ℝ}

private theorem equality_by_rank (hp : 0 < p) (hle : p ≤ 1 / 32) (b : N → ℚ)
    (k : ℕ) : ∀ {J : Type} [Fintype J] (A : Matrix N J ℚ), A.rank = k →
      (2 * mergeAlpha p)^A.rank * signMass A b = lazyMass p A → b = 0 ∧ Paired A := by
  induction k with
  | zero =>
    intro J inst A hr he
    have hm := positive_equality_hit hp.le (by linarith) A b he
    have hb := Merge.hits_range hm
    have hz : A.mulVecLin.range = ⊥ :=
      Submodule.finrank_eq_zero.mp (A.finrank_range_mulVecLin.trans hr)
    rw [hz, Submodule.mem_bot] at hb
    exact ⟨hb, paired_rank_zero A hr⟩
  | succ k ih =>
    intro J inst A hr he
    obtain ⟨R, instR, q, same, hd, hz, hB⟩ := equality_step hp hle A b (by omega) he
    have hbr : (Merge.combine A q (Merge.direction same)).rank = k := by omega
    obtain ⟨hb, hpaired⟩ := ih _ hbr hB
    exact ⟨hb, paired_restore A q same hd hz hpaired⟩

/-- Equality in the optimal comparison at one positive parameter through
1/32 identifies both the target and the entire nonzero column structure. -/
theorem comparison_eq_iff (hp : 0 < p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℚ) (b : N → ℚ) :
    (2 * (1 - 4*p + 6*p^2)) ^ A.rank * signMass A b = lazyMass p A ↔
      b = 0 ∧ Paired A := by
  refine ⟨equality_by_rank hp hle b A.rank A rfl, ?_⟩
  rintro ⟨rfl, hpaired⟩
  exact hpaired.comparison_eq p

/-- Every nonzero affine target gives strict inequality in this interval. -/
theorem comparison_strict_of_ne_zero (hp : 0 < p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℚ) (b : N → ℚ) (hb : b ≠ 0) :
    (2 * (1 - 4*p + 6*p^2)) ^ A.rank * signMass A b < lazyMass p A :=
  (comparison hp.le hle A b).lt_of_ne fun he => hb ((comparison_eq_iff hp hle A b).mp he).1

end LazyWalk.Exact
