module

public import FiniteMath.ExactWalk.EqualityStrict
public import FiniteMath.ExactWalk.Optimal

@[expose] public section

/-!
# A rank-lowering merge in any equality case

Use the correlated pair from the reverse comparison. With the appropriate
orientation its merged fair mass is strictly larger than the original
mass divided by the lazy merge cost. The comparison on the smaller
matrix then forces a rank drop. Equality propagates to that matrix.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I N R : Type} [Fintype I] {p : ℝ}

private theorem orientation_exists (hle : p ≤ 1 / 32) (A : Matrix N I ℚ) (b : N → ℚ)
    (hm : 0 < signMass A b) (q : Merge.Order I R) [Fintype R]
    (hc : 14 / 100 < |condPair A b (q none) (q (some none))|) :
    ∃ same : Bool, signMass A b <
      mergeAlpha p * signMass (Merge.combine A q (Merge.direction same)) b := by
  let c := condPair A b (q none) (q (some none))
  have ht : 1 / mergeAlpha p - 1 < |c| := (mergeAlpha_gap_32 hle).2.trans hc
  obtain ⟨same, hs⟩ : ∃ same : Bool, (if same then (1 : ℝ) else -1) * c = |c| := by
    rcases le_total 0 c with h | h
    · exact ⟨true, by simp [abs_of_nonneg h]⟩
    · exact ⟨false, by simp [abs_of_nonpos h]⟩
  have hbound : 1 < mergeAlpha p * (1 + |c|) := by
    rw [mul_comm, ← div_lt_iff₀ (mergeAlpha_pos p)]
    linarith
  refine ⟨same, ?_⟩
  rw [Merge.signMass_condPair A q same b hm, ← mul_assoc, show
    (if same then (1 : ℝ) else -1) * condPair A b (q none) (q (some none)) = |c| from hs]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hbound hm

variable [Fintype N]

/-- A strict fair gain at equality forces a rank drop. The two inequalities
on lazy mass and on the smaller comparison must both be equalities. -/
theorem equality_merge [Fintype R] (hp : 0 < p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℚ) (b : N → ℚ)
    (he : (2 * mergeAlpha p)^A.rank * signMass A b = lazyMass p A)
    (q : Merge.Order I R) (same : Bool)
    (hg : signMass A b <
      mergeAlpha p * signMass (Merge.combine A q (Merge.direction same)) b) :
    let B := Merge.combine A q (Merge.direction same)
    A.rank = B.rank + 1 ∧ B.col none = 0 ∧
      (2 * mergeAlpha p)^B.rank * signMass B b = lazyMass p B := by
  intro B
  have ha := mergeAlpha_pos p
  have hq : p ≤ 1 / 4 := by linarith
  have hm := positive_equality_hit hp.le hq A b he
  have hmB : 0 < signMass B b := pos_of_mul_pos_right (hm.trans hg) ha.le
  have hcomp : (2 * mergeAlpha p)^B.rank * signMass B b ≤ lazyMass p B :=
    comparison hp.le hle B b
  have hlazy : mergeAlpha p * lazyMass p B ≤ lazyMass p A :=
    Merge.lazy_combine hp.le hq A q same
  have hscaled := mul_le_mul_of_nonneg_left hcomp ha.le
  have hd : A.rank = B.rank + 1 := by
    rcases Merge.rank_cases A q (Merge.direction same) with hr | hr
    · change B.rank = A.rank at hr
      have hbad := (hscaled.trans hlazy).trans_eq he.symm
      rw [hr, mul_left_comm] at hbad
      exact (hg.not_ge ((mul_le_mul_iff_right₀ (by positivity)).mp hbad)).elim
    · exact hr
  have hdouble : signMass B b = 2 * signMass A b :=
    Merge.double_of_drop A q same b (by change B.rank < A.rank; omega) hmB
  have hid : mergeAlpha p * ((2 * mergeAlpha p)^B.rank * signMass B b) =
      lazyMass p A := by
    rw [← he, hdouble, hd, pow_succ]
    ring
  have heq : mergeAlpha p * lazyMass p B = lazyMass p A :=
    le_antisymm hlazy (hid.ge.trans hscaled)
  refine ⟨hd, ?_, mul_left_cancel₀ ha.ne' (hid.trans heq.symm)⟩
  by_contra hn
  exact (lazy_merge_strict hp hq A q same hn).ne heq

/-- Each positive-rank equality case admits a merge that lowers rank,
replaces the pair by a zero column and preserves equality at the same target. -/
theorem equality_step (hp : 0 < p) (hle : p ≤ 1 / 32)
    (A : Matrix N I ℚ) (b : N → ℚ) (hk : 0 < A.rank)
    (he : (2 * mergeAlpha p)^A.rank * signMass A b = lazyMass p A) :
    ∃ (R : Type) (_ : Fintype R) (q : Merge.Order I R) (same : Bool),
      let B := Merge.combine A q (Merge.direction same)
      A.rank = B.rank + 1 ∧ B.col none = 0 ∧
        (2 * mergeAlpha p)^B.rank * signMass B b = lazyMass p B := by
  have hm := positive_equality_hit hp.le (by linarith) A b he
  obtain ⟨i, j, hij, hc⟩ := large_pair hp hle b A hk hm he.ge
  obtain ⟨R, inst, q, hi, hj⟩ := Merge.order_exists hij
  obtain ⟨same, hg⟩ := orientation_exists hle A b hm q (by rw [hi, hj]; exact hc)
  exact ⟨R, inst, q, same, equality_merge hp hle A b he q same hg⟩

end LazyWalk.Exact
