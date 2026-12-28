module

public import Review.ExpansionProof.SpanSelection

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Finset Module
open scoped Classical Matrix

variable {m l k d s t : ℕ} {x : Sample m l}

/-- The two exclusions both pass to any restriction using spanning rows and columns.
Each collection spans in the complete matrix before either restriction is made. -/
theorem unbordered.restrict_spanning (hx : unbordered t s x)
    {r : Fin k → Fin m} {c : Fin d → Fin l}
    (hir : Function.Injective r) (hic : Function.Injective c)
    (hr : spanningColumns (transpose x) r) (hc : spanningColumns x c) :
    unbordered t s (subSample r c x) := by
  refine ⟨((realMat x).rank_submatrix_le r c).trans hx.1, ?_, ?_⟩
  · exact fun h => hx.2.1 (hc.rowLocal_of_restriction hir h)
  · exact fun h => hx.2.2 (hr.rowLocal_of_restriction hic h)

private theorem exists_long_normal_of_not_full (hn : ¬ full (mat x))
    (hs : ¬ rowLocal 1 s x) : ∃ u, normal x u ∧ s < twoSupport u := by
  obtain ⟨u, hu, hnormal⟩ := (not_full_iff_exists_normal x).mp hn
  have hne : u ≠ 0 := by
    intro he
    simp [he] at hu
  exact ⟨u, hnormal, hnormal.long_support hne hs⟩

/-- The common square of t+1 spanning rows and t+1 spanning columns is singular,
pair-free and has every nonzero relation supported on more than s positions.
Each relation remains valid across its full strip. -/
theorem exists_twoSquare (hm : t+1 ≤ m) (hl : t+1 ≤ l) (hs : 2 ≤ s)
    (x : Sample m l) (hx : unbordered t s x) :
    ∃ I J, twoSquare t s x I J := by
  have ht : (realMat x).rank ≤ t+1 := hx.1.trans (Nat.le_succ _)
  have htt : (realMat (transpose x)).rank ≤ t+1 := by
    rw [realMat_transpose, Matrix.rank_transpose]
    exact ht
  obtain ⟨I, hi, hr⟩ := exists_spanning_columns (transpose x) htt hm
  obtain ⟨J, hj, hc⟩ := exists_spanning_columns x ht hl
  let r := I.orderEmbOfFin hi
  let c := J.orderEmbOfFin hj
  let Y := subSample r c x
  have hY : unbordered t s Y := hx.restrict_spanning r.injective c.injective hr hc
  have hn : ¬ full (mat Y) := by
    intro hf
    have hfull : (realMat Y).rank = t+1 := (full_iff_real_rank_eq _).mp hf
    exact (Nat.not_succ_le_self t) (hfull.symm.trans_le hY.1)
  have hn' : ¬ full (mat (transpose Y)) := mt (full_iff_full_transpose Y).mpr hn
  exact ⟨I, J, hi, hj, ⟨hn, pairFree_of_not_rowLocal hs hY.2.1 hY.2.2⟩,
    exists_long_normal_of_not_full hn hY.2.1,
    exists_long_normal_of_not_full hn' hY.2.2,
    fun _ hu => hc.normal_strip hu, fun _ hv => hr.normal_strip hv⟩

end FiniteMath.Boundary
end
