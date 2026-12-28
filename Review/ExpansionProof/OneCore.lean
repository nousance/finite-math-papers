module

public import Review.ExpansionProof.LocalRank
public import Review.ExpansionProof.SpanSelection

@[expose] public section

/-!
# A deterministic square inside an unlocalized sample

Delete a short dependent row whenever one exists. Restoring a deletion
raises the defect budget by one, so the procedure stops with at least
`t+1` rows. Each deletion preserves the span of the complete rows.
Choose `t+1` spanning rows there, and independently choose columns by
the same procedure on the original transpose. Their intersection keeps
the exclusions on both strips.
-/

noncomputable section
namespace FiniteMath.Boundary.OneSide

open Finset Function
open scoped Classical Matrix

variable {m l k d t s a : ℕ}

/-- The span of the retained rows also contains the deleted pivot. -/
private theorem restore_span {x : Sample (m+1) l} {i : Fin (m+1)}
    {I : Finset (Fin (m+1))} {r : Fin k → Fin m}
    (hi : i ∉ I) (hp : (realMat x).row i ∈ localSpan x I)
    (hr : spanningColumns (transpose (dropRow i x)) r) :
    spanningColumns (transpose x) (i.succAbove ∘ r) := by
  let S := Submodule.span ℝ (Set.range ((realMat x).row ∘ (i.succAbove ∘ r)))
  have hretained (j : Fin (m+1)) (hj : j ≠ i) : (realMat x).row j ∈ S := by
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hj
    exact hr u
  have hspan : localSpan x I ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact hretained j (fun h => hi (h ▸ hj))
  intro j
  by_cases hj : j = i
  · subst j
    exact hspan hp
  · exact hretained j hj

/-- Select a spanning strip with no nonzero row relation on at most
`s` labels. Only the row exclusion is required for this selection. -/
theorem spanning_rows (ha : 0 < a) (x : Sample (t+a) l)
    (hrank : (realMat x).rank ≤ t) (hx : ¬ rowLocal a s x) :
    ∃ I : Finset (Fin (t+a)), ∃ hi : I.card = t+1,
      spanningColumns (transpose x) (I.orderEmbOfFin hi) ∧
      ¬ rowLocal 1 s (subSample (I.orderEmbOfFin hi) id x) := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases hshort : rowLocal 1 s x
    · have ha' : 0 < a := by
        by_contra! h
        have he : a = 0 := by omega
        subst a
        exact hx hshort
      obtain ⟨i,H,hsize,hi,hp⟩ := local_pivot hshort
      have hd : ¬ rowLocal a s (dropRow i x) :=
        fun h => hx (local_restore hsize hi hp h)
      have hr : (realMat (dropRow i x)).rank ≤ t :=
        ((realMat x).rank_submatrix_le i.succAbove id).trans hrank
      obtain ⟨J,hJ,hspan,hno⟩ := ih ha' (dropRow i x) hr hd
      let K := J.image i.succAbove
      have hK : K.card = t+1 := (card_image_of_injective _ Fin.succAbove_right_injective).trans hJ
      have he : i.succAbove ∘ J.orderEmbOfFin hJ = K.orderEmbOfFin hK :=
        orderEmbOfFin_unique hK (fun j => mem_image_of_mem _ (J.orderEmbOfFin_mem hJ j))
          ((Fin.strictMono_succAbove i).comp (J.orderEmbOfFin hJ).strictMono)
      refine ⟨K,hK,?_⟩
      rw [← he]
      exact ⟨restore_span hi hp hspan,hno⟩
    · have ht : (realMat (transpose x)).rank ≤ t+1 := by
        rw [realMat_transpose,Matrix.rank_transpose]
        exact hrank.trans (Nat.le_succ _)
      obtain ⟨I,hi,hspan⟩ := exists_spanning_columns (transpose x) ht (by omega)
      have hall : spanningColumns x id := fun j => Submodule.subset_span ⟨j,rfl⟩
      exact ⟨I,hi,hspan,fun h => hshort
        (hall.rowLocal_of_restriction (I.orderEmbOfFin hi).injective h)⟩

private theorem no_short_intersection {x : Sample m l} {r : Fin k → Fin m} {c : Fin d → Fin l}
    (hc : spanningColumns x c) (h : ¬ rowLocal 1 s (subSample r id x)) :
    ¬ rowLocal 1 s (subSample r c x) := by
  intro he
  obtain ⟨u,hu,hne,hs⟩ := (rowLocal_one_iff_normal _ _).mp he
  exact h ((rowLocal_one_iff_normal _ _).mpr ⟨u,hc.normal_strip hu,hne,hs⟩)

private theorem long_normal {x : Sample m l} (hn : ¬ full (mat x))
    (hs : ¬ rowLocal 1 s x) : ∃ u, normal x u ∧ s < twoSupport u := by
  obtain ⟨u,hu,h⟩ := (not_full_iff_exists_normal x).mp hn
  have hne : u ≠ 0 := by
    intro he
    simp [he] at hu
  exact ⟨u,h,h.long_support hne hs⟩

/-- A sample with neither localized defect contains a singular pair-free
square whose normals persist across the two complete strips. -/
theorem core_of_unlocalized {a b t s : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : 2 ≤ s)
    (x : Sample (t+a) (t+b)) (hx : unlocalized t a b s x) :
    ∃ I J, twoSquare t s x I J := by
  obtain ⟨I,hi,hr,hrow⟩ := spanning_rows ha x hx.1 hx.2.1
  obtain ⟨J,hj,hc,hcol⟩ := spanning_rows hb (transpose x) (unlocalized_transpose hx).1 hx.2.2
  let r := I.orderEmbOfFin hi
  let c := J.orderEmbOfFin hj
  let Y := subSample r c x
  have hleft : ¬ rowLocal 1 s Y := no_short_intersection hc hrow
  have hright : ¬ rowLocal 1 s (transpose Y) :=
    no_short_intersection (x := transpose x) hr hcol
  have hrank : (realMat Y).rank ≤ t := ((realMat x).rank_submatrix_le r c).trans hx.1
  have hn : ¬ full (mat Y) := by
    intro h
    have he : (realMat Y).rank = t+1 := (full_iff_real_rank_eq _).mp h
    omega
  have hn' : ¬ full (mat (transpose Y)) := mt (full_iff_full_transpose Y).mpr hn
  exact ⟨I,J,hi,hj,⟨hn,pairFree_of_not_rowLocal hs hleft hright⟩,
    long_normal hn hleft,long_normal hn' hright,
    fun _ h => hc.normal_strip h,fun _ h => hr.normal_strip h⟩

end FiniteMath.Boundary.OneSide
end
