module

public import FiniteMath.ExactWalk.EqualityBase

@[expose] public section

/-!
# Restoring a pair after a rank drop

A vanished merged column cannot belong to any nonzero pair. Its two
original columns can therefore be inserted as a new disjoint pair.
The lost rank guarantees independence of the restored representative.
-/

noncomputable section
namespace LazyWalk.Exact

open Finset Matrix
open scoped Classical

variable {I N R : Type} {k : ℕ}

/-- Insert two new indices before the pairs inherited from the merged list.
The index none in the merged list is reserved for the zero column. -/
private def insertPairs (q : Merge.Order I R) (f : Fin k × Bool ↪ Option R)
    (hf : ∀ z, f z ≠ none) : Fin (k+1) × Bool ↪ I where
  toFun z := Fin.cons (α := fun _ => I) (if z.2 then q (some none) else q none)
    (fun i => q (some (f (i, z.2)))) z.1
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => cases a <;> cases b <;> simp
      | succ j => cases a <;> simp [Ne.symm (hf (j, b))]
    | succ i =>
      cases j using Fin.cases with
      | zero => cases b <;> simp [hf (i, a)]
      | succ j => simp

private theorem insert_first (q : Merge.Order I R) (f : Fin k × Bool ↪ Option R)
    (hf : ∀ z, f z ≠ none) :
    insertPairs q f hf (0, false) = q none := by rfl

private theorem insert_second (q : Merge.Order I R) (f : Fin k × Bool ↪ Option R)
    (hf : ∀ z, f z ≠ none) :
    insertPairs q f hf (0, true) = q (some none) := by rfl

private theorem insert_old (q : Merge.Order I R) (f : Fin k × Bool ↪ Option R)
    (hf : ∀ z, f z ≠ none) (i : Fin k) (a : Bool) :
    insertPairs q f hf (i.succ, a) = q (some (f (i, a))) := by rfl

variable [Fintype I] [Fintype R]

private theorem first_independent (A : Matrix N I ℚ) (q : Merge.Order I R) (s : ℚ)
    (hr : (Merge.combine A q s).rank < A.rank) :
    A.col (q none) ∉ (Merge.combine A q s).mulVecLin.range := by
  intro h
  have hle : A.mulVecLin.range ≤ (Merge.combine A q s).mulVecLin.range :=
    (Merge.range_le_sup A q s).trans
      (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr h))
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin] at hr
  exact hr.not_ge (Submodule.finrank_mono hle)

omit [Fintype I] [Fintype R] in
private theorem vanishing_pair (A : Matrix N I ℚ) (q : Merge.Order I R) (same : Bool)
    (hz : (Merge.combine A q (Merge.direction same)).col none = 0) :
    A.col (q (some none)) = A.col (q none) ∨ A.col (q (some none)) = -A.col (q none) := by
  have h : Merge.direction same • A.col (q none) + A.col (q (some none)) = 0 := by
    funext i
    exact congrFun hz i
  have he := (add_eq_zero_iff_neg_eq.mp h).symm
  cases same
  · left
    simpa [Merge.direction] using he
  · right
    simpa [Merge.direction] using he

/-- If a merge lowers rank by one and its new column vanishes, a pairing
of the merged matrix lifts to a pairing of the original matrix. -/
theorem paired_restore (A : Matrix N I ℚ) (q : Merge.Order I R) (same : Bool)
    (hr : A.rank = (Merge.combine A q (Merge.direction same)).rank + 1)
    (hz : (Merge.combine A q (Merge.direction same)).col none = 0)
    (hp : Paired (Merge.combine A q (Merge.direction same))) :
    Paired A := by
  let B := Merge.combine A q (Merge.direction same)
  change Paired B at hp
  change B.col none = 0 at hz
  change A.rank = B.rank + 1 at hr
  obtain ⟨f, hlin, hpair, hrest⟩ := hp
  have hf (z : Fin B.rank × Bool) : f z ≠ none := by
    rintro he
    have h0 : B.col (f z) = 0 := by rw [he, hz]
    obtain ⟨i, a⟩ := z
    have hn : B.col (f (i, false)) ≠ 0 := hlin.ne_zero i
    cases a
    · exact hn h0
    · rcases hpair i with h | h
      · exact hn (h.symm.trans h0)
      · exact hn (neg_eq_zero.mp (h.symm.trans h0))
  have hcol (z : Option R) (hne : z ≠ none) :
      A.col (q (some z)) = B.col z := by
    cases z
    · contradiction
    · rfl
  let e := insertPairs q f hf
  have hold (i : Fin B.rank) (a : Bool) :
      A.col (e (i.succ, a)) = B.col (f (i, a)) := by
    rw [show e (i.succ, a) = _ from insert_old q f hf i a, hcol _ (hf _)]
  unfold Paired
  rw [hr]
  refine ⟨e, ?_, ?_, ?_⟩
  · have hrep : (fun i => A.col (e (i, false))) =
        (Fin.cons (A.col (q none)) (fun i => B.col (f (i, false))) :
          Fin (B.rank + 1) → N → ℚ) := by
      funext i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact congrArg A.col (insert_first q f hf)
      | succ i => rw [Fin.cons_succ]; exact hold i false
    rw [hrep]
    apply hlin.finCons
    intro hmem
    have hsub : Set.range (fun i => B.col (f (i, false))) ⊆ Set.range B.col := by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    have hfirst : A.col (q none) ∉ B.mulVecLin.range :=
      first_independent A q (Merge.direction same) (by change B.rank < _; omega)
    apply hfirst
    rw [range_mulVecLin]
    exact Submodule.span_mono hsub hmem
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [show e (0, true) = _ from insert_second q f hf,
        show e (0, false) = _ from insert_first q f hf]
      exact vanishing_pair A q same hz
    | succ i =>
      rw [hold, hold]
      exact hpair i
  · intro j hj
    obtain ⟨z, rfl⟩ := q.surjective j
    rcases z with _ | (_ | r)
    · exact (hj ⟨(0, false), insert_first q f hf⟩).elim
    · exact (hj ⟨(0, true), insert_second q f hf⟩).elim
    · rw [hcol _ (by simp)]
      apply hrest
      rintro ⟨⟨i, a⟩, he⟩
      exact hj ⟨(i.succ, a), (insert_old q f hf i a).trans (by rw [he])⟩

/-- Rank zero means that every column vanishes. -/
theorem paired_rank_zero [Fintype N] (A : Matrix N I ℚ) (hr : A.rank = 0) :
    Paired A := by
  have hspan : Submodule.span ℚ (Set.range A.col) = ⊥ :=
    Submodule.finrank_eq_zero.mp (A.finrank_span_range_col.trans hr)
  unfold Paired
  rw [hr]
  let e : Fin 0 × Bool ↪ I := ⟨fun p => Fin.elim0 p.1, fun p => Fin.elim0 p.1⟩
  refine ⟨e, linearIndependent_empty_type, fun i => Fin.elim0 i, ?_⟩
  intro j _
  have hm : A.col j ∈ Submodule.span ℚ (Set.range A.col) :=
    Submodule.subset_span (Set.mem_range_self j)
  rw [hspan, Submodule.mem_bot] at hm
  exact hm

end LazyWalk.Exact
