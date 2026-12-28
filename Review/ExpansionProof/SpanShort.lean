module

public import Review.ExpansionProof.TwoSideBridge

@[expose] public section

noncomputable section
namespace FiniteMath.Boundary

open Finset Module
open scoped Classical Matrix

variable {m l k d s t : ℕ} {x : Sample m l}

/-- On any specified set of indices, positive row defect means dependence. -/
private theorem small_rank_iff_not_independent (x : Sample m l) (I : Finset (Fin m)) :
    ((realMat x).submatrix (fun i : ↥I => i.val) id).rank + 1 ≤ I.card ↔
      ¬ LinearIndependent ℝ (fun i : ↥I => (realMat x).row i.val) := by
  let M := (realMat x).submatrix (fun i : ↥I => i.val) id
  change M.rank + 1 ≤ I.card ↔ ¬ LinearIndependent ℝ M.row
  have hle : M.rank ≤ I.card := (M.rank_le_card_height).trans_eq (Fintype.card_coe I)
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Matrix.finrank_span_range_row,
    Fintype.card_coe]
  omega

theorem normal_iff_sum_rows (x : Sample m l) (u : Fin m → ℝ) :
    normal x u ↔ ∑ i, u i • (realMat x).row i = 0 := by
  rw [normal_iff_vecMul_eq_zero, Matrix.vecMul_eq_sum]
  rfl

/-- A short rank-defective row set is equivalent to one nonzero normal supported
on at most the specified number of row labels. -/
theorem rowLocal_one_iff_normal (x : Sample m l) (s : ℕ) :
    rowLocal 1 s x ↔ ∃ u, normal x u ∧ u ≠ 0 ∧ twoSupport u ≤ s := by
  constructor
  · rintro ⟨I, hI, hd⟩
    rw [one_mul] at hI
    obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.mp
      ((small_rank_iff_not_independent x I).mp hd)
    let v : Fin m → ℝ := fun j => if hj : j ∈ I then u ⟨j, hj⟩ else 0
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [normal_iff_sum_rows, ← sum_subset (subset_univ I) (fun j _ hj => by simp [v, hj]),
        ← sum_coe_sort]
      refine Eq.trans ?_ hu
      exact Finset.sum_congr rfl fun j _ => by simp [v, j.property]
    · exact Function.ne_iff.mpr ⟨i.val, by simpa [v, i.property] using hi⟩
    · refine le_trans (Finset.card_le_card ?_) hI
      intro j hj
      by_contra h
      exact (mem_filter.mp hj).2 (by simp [v, h])
  · rintro ⟨u, hu, hne, hs⟩
    let I := univ.filter (fun i => u i ≠ 0)
    have hsum : ∑ i ∈ I, u i • (realMat x).row i = 0 := by
      refine (sum_subset (subset_univ I) ?_).trans ((normal_iff_sum_rows x u).mp hu)
      intro i _ hi
      have hzero : u i = 0 := by simpa [I] using hi
      rw [hzero, zero_smul]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨I, by simpa [I, twoSupport] using hs, (small_rank_iff_not_independent x I).mpr ?_⟩
    apply Fintype.not_linearIndependent_iff.mpr
    refine ⟨fun j => u j.val, ?_, ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, hi⟩
    rw [← sum_coe_sort] at hsum
    exact hsum

/-- Excluding short row sets forces every nonzero left normal to have long support. -/
theorem normal.long_support {u : Fin m → ℝ} (hu : normal x u) (hne : u ≠ 0)
    (hx : ¬ rowLocal 1 s x) : s < twoSupport u :=
  lt_of_not_ge fun hs => hx ((rowLocal_one_iff_normal x s).mpr ⟨u, hu, hne, hs⟩)

private theorem support_single_le (i : Fin l) :
    twoSupport (Pi.single i (1 : ℝ)) ≤ 1 := by
  refine le_trans (Finset.card_le_card ?_) (card_singleton i).le
  intro j hj
  by_contra hn
  exact (mem_filter.mp hj).2 (by simp [show j ≠ i by simpa using hn])

private theorem support_pair_le (i j : Fin l) (a : ℝ) :
    twoSupport (Pi.single i (1 : ℝ) + Pi.single j a) ≤ 2 := by
  have hc : ({i, j} : Finset (Fin l)).card ≤ 2 :=
    (card_insert_le i {j}).trans (by simp)
  refine le_trans (Finset.card_le_card ?_) hc
  intro k hk
  by_contra hn
  simp only [mem_insert, mem_singleton, not_or] at hn
  exact (mem_filter.mp hk).2 (by simp [hn.1, hn.2])

/-- Zero columns and equal or opposite pairs yield one- or two-coordinate normals.
No assumption on the other columns is required. -/
theorem colsPairFree_of_not_rowLocal (hs : 2 ≤ s) (hx : ¬ rowLocal 1 s (transpose x)) :
    colsPairFree x := by
  constructor
  · intro i hzero
    have hn : normal (transpose x) (Pi.single i 1) := by
      intro k
      change ∑ j, (vector (x j) k : ℝ) * (Pi.single i 1 : Fin l → ℝ) j = 0
      simp [Pi.single_apply, hzero]
    have hne : Pi.single i (1 : ℝ) ≠ (0 : Fin l → ℝ) :=
      Function.ne_iff.mpr ⟨i, by simp⟩
    exact (not_lt_of_ge ((support_single_le i).trans (by omega))) (hn.long_support hne hx)
  · intro i j hij
    have hpair (a : ℝ) (he : ∀ k, (vector (x i) k : ℝ) + (vector (x j) k : ℝ) * a = 0) :
        False := by
      let u : Fin l → ℝ := Pi.single i 1 + Pi.single j a
      have hne : u ≠ 0 := Function.ne_iff.mpr ⟨i, by simp [u, hij]⟩
      have hn : normal (transpose x) u := by
        intro k
        change ∑ b, (vector (x b) k : ℝ) * u b = 0
        simpa [u, Pi.single_apply, mul_add, Finset.sum_add_distrib] using he k
      exact (not_lt_of_ge ((support_pair_le i j a).trans hs)) (hn.long_support hne hx)
    constructor
    · intro heq
      exact hpair (-1) (by intro k; simp [heq])
    · intro heq
      exact hpair 1 (by intro k; simp [heq])

theorem pairFree_of_not_rowLocal (hs : 2 ≤ s) (hr : ¬ rowLocal 1 s x)
    (hc : ¬ rowLocal 1 s (transpose x)) : pairFree x :=
  ⟨colsPairFree_of_not_rowLocal hs hc, colsPairFree_of_not_rowLocal (x := transpose x) hs hr⟩

end FiniteMath.Boundary
end
