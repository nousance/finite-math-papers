module

public import Review.BinaryProductProof.SpectrumRows
public import Review.BinaryProductProof.SpectrumOrdinary

@[expose] public section

/-! # Every decoding has the claimed rank and minimal deletion

After undoing the column phases, the two columns at a paired coordinate
sum to twice a common vector supported on the exceptional rows. Thus one
column per coordinate and this vector suffice. The ordinary rows span at
least h dimensions by density. Any surviving exceptional row violates the
signed equality between a pair of columns and adds one more dimension.
-/

noncomputable section
namespace SignProjection.Spectrum

open Finset Hierarchy Labels
open scoped Classical

variable {I J : Type} [Fintype I] {h : ℕ} {E : Finset I} {A : Matrix I J ℝ} {z : I}

namespace Code

private def exceptionVector (d : Code E J h) (i : I) : ℝ :=
  if i ∈ E then turn (d.rs i) 1 else 0

private def unphased (d : Code E J h) (z : I) (j : J) (i : I) : ℝ :=
  turn (d.cs j) (d.decode z i j)

private lemma pair_sum (d : Code E J h) (z : I) {j k : J} (ne : j ≠ k)
    (same : (d.slot j).1 = (d.slot k).1) :
    unphased d z j + unphased d z k = exceptionVector d + exceptionVector d := by
  funext i
  simp only [Pi.add_apply, unphased, exceptionVector]
  by_cases hi : i ∈ E
  · have pj : Paired d.slot j := ⟨k,ne.symm,same.symm⟩
    have pk : Paired d.slot k := ⟨j,ne,same⟩
    rw [d.inside z hi, d.inside z hi, turn_twice, turn_twice]
    simp [rel,pj,pk,hi,turn]
  · have diff : (d.slot j).2 ≠ (d.slot k).2 := fun h => ne (d.slot.injective (Prod.ext same h))
    let l : Outside E := ⟨i,mem_compl.mpr hi⟩
    rw [ite_eq_right hi]
    change turn (d.cs j) (d.decode z l.val j) + turn (d.cs k) (d.decode z l.val k) = _
    rw [d.outside z l, d.outside z l, turn_twice, turn_twice, same,
      turn_order (d.rs _) (d.slot j).2, turn_order (d.rs _) (d.slot k).2]
    cases hj : (d.slot j).2 <;> cases hk : (d.slot k).2 <;>
      simp [turn, hj, hk] at diff ⊢

variable [Fintype J]

private lemma upper_rank (d : Code E J h) (z : I) (r : RangeOK E J h) :
    (d.decode z).rank ≤ h+1 := by
  choose v hv using slots_onto d.slot r.columns
  let U := univ.image (fun a : Fin h => unphased d z (v a))
  let B := insert (exceptionVector d) U
  have base (a : Fin h) : unphased d z (v a) ∈ space B :=
    Submodule.subset_span (mem_insert_of_mem (mem_image_of_mem _ (mem_univ a)))
  have hc : exceptionVector d ∈ space B := Submodule.subset_span (mem_insert_self _ _)
  have all (j : J) : unphased d z j ∈ space B := by
    let a := (d.slot j).1
    by_cases he : j = v a
    · rw [he]; exact base a
    rw [eq_sub_of_add_eq (d.pair_sum z he (hv a).symm)]
    exact (space B).sub_mem ((space B).add_mem hc hc) (base a)
  have sub : Submodule.span ℝ (Set.range (d.decode z).col) ≤ space B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hj : unphased d z j = turn (d.cs j) 1 • (d.decode z).col j := by
      funext i
      cases he : d.cs j <;> simp [unphased,he,turn]
    have hh := all j
    rw [hj] at hh
    cases he : d.cs j
    · simpa [he,turn] using hh
    · simpa [he,turn] using (space B).neg_mem hh
  rw [← Matrix.finrank_span_range_col]
  refine (Submodule.finrank_mono sub).trans ((finrank_span_finset_le_card B).trans ?_)
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (card_fin h).le) 1)

end Code

variable [Fintype J]

private lemma retained_rank (r : RangeOK E J h) (hs : ∀ i j, IsSign (A i j))
    (hr : Reduced A.row) : h ≤ (remaining A E).rank := by
  have hi := r.columns
  have many := (abundant r.size (by omega) r.high).1
  have small := r.small
  have count := card_compl_add_card E
  have large : h ≤ dim (Eᶜ.image A.row) := by
    by_contra! low
    have cap := (retained_signs A hs hr Eᶜ).trans (Nat.pow_le_pow_right (by decide)
      (show dim (Eᶜ.image A.row) ≤ h-1 by omega))
    unfold H at many
    omega
  rw [← Matrix.finrank_span_range_row]
  refine large.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
  intro f hf
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
  exact ⟨⟨i,hi⟩,rfl⟩

private lemma rank_strict {F : Finset I} (proper : F ⊂ E) {j k : J} {t : Bool}
    (twin : ∀ i, (A i j = turn t (A i k) ↔ i ∉ E)) :
    (remaining A E).rank < (remaining A F).rank := by
  let W := Submodule.span ℝ (Set.range (remaining A E).row)
  have onW : ∀ w ∈ W, w j = turn t (w k) := by
    intro w hw
    change w ∈ Submodule.span ℝ (Set.range (remaining A E).row) at hw
    induction hw using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact (twin i.val).mpr (mem_compl.mp i.property)
    | zero => cases t <;> simp [turn]
    | add a b _ _ ha hb =>
      rw [Pi.add_apply, Pi.add_apply, ha, hb]
      cases t <;> simp [turn,add_comm]
    | smul c a _ ha =>
      rw [Pi.smul_apply, Pi.smul_apply, ha]
      cases t <;> simp [turn]
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono ?_) ?_
  · rintro _ ⟨i,rfl⟩
    exact ⟨⟨i.val, (compl_le_compl proper.1) i.property⟩,rfl⟩
  · intro sub
    obtain ⟨i, hi, hf⟩ := exists_of_ssubset proper
    have hw : (remaining A F).row ⟨i,mem_compl.mpr hf⟩ ∈ W :=
      sub (Submodule.subset_span (Set.mem_range_self _))
    exact (twin i).mp (onW _ hw) hi

/-- A decoded matrix lies above the second cutoff and its exceptional
row set is an inclusion-minimal rank-lowering deletion. -/
theorem Code.sound (d : Code E J h) (hz : z ∈ E) (r : RangeOK E J h) :
    High (d.decode z) h ∧ Minimal (d.decode z) E := by
  obtain ⟨j,k,t,twin⟩ := d.twins z r
  have hr := d.rows hz r
  have low := retained_rank r (d.signed z) hr
  have upper := d.upper_rank z r
  have drop : Drops (d.decode z) E :=
    (rank_strict (empty_ssubset.mpr r.nonempty) twin).trans_le
      ((d.decode z).rank_submatrix_le _ _)
  have rank := le_antisymm upper (Nat.succ_le_of_lt (low.trans_lt drop))
  have cols := r.columns
  have size := r.size
  have many := (abundant size (by omega) r.high).1
  have := Boundary.growth size
  refine ⟨⟨size, d.signed z, hr, d.columns hz r, rank, by omega, by omega, r.high⟩, drop, ?_⟩
  intro F proper
  exact not_lt_of_ge (upper.trans (Nat.succ_le_of_lt (low.trans_lt (rank_strict proper twin))))

end SignProjection.Spectrum
