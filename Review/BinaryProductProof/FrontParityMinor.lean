module

public import Review.BinaryProductProof.FrontParityDelete
public import Review.BinaryProductProof.FrontOrderBound

@[expose] public section

/-! # The smaller matrix still has a maximal pair of sizes -/

noncomputable section
namespace SignProjection.Front.Parity

open Set Module
open scoped Classical


variable {m a b j : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
variable {M : Matrix X Y ℝ}

/-- The bound on the rank is enough. If the larger pair is maximal,
the smaller pair admits neither an increase of size nor a drop in rank. -/
theorem parent (size : Below j (a,b)) (le : j ≤ m) (pair : (2*a,b+1) ∈ front (m+1)) :
    j = m ∧ (a,b) ∈ front m := by
  constructor
  · refine le_antisymm le (le_of_not_gt fun lt => ?_)
    have e := antichain pair (q := (2*(2*a),b+1+1)) (Prod.mk_le_mk.2 ⟨by omega, by omega⟩)
      (raise_size size.double lt).double
    have := (Prod.mk.inj e).2
    omega
  · obtain ⟨⟨u,v⟩,huv,h⟩ := raise_size size le
    have l₁ : a ≤ u := h.1
    have l₂ : b ≤ v := h.2
    have e := antichain pair (q := (2*u,v+1))
      (Prod.mk_le_mk.2 ⟨by omega, by omega⟩) (Below.double ⟨_,huv,le_rfl⟩)
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    rwa [show a = u by omega, show b = v by omega]

/-- Restrict to rows on which a particular nonzero column vanishes. -/
theorem rank_cut {A : Type} [Fintype A] (r : A → X) {v : Y}
    (off : ∀ x, M (r x) v = 0) {u : X} (on_ : M u v = 1) :
    (M.submatrix r id).rank < M.rank := by
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row M]
  refine Submodule.finrank_lt_finrank_of_lt ⟨Submodule.span_mono ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨r x,rfl⟩
  · intro le
    have mem := le (Submodule.subset_span (mem_range_self u))
    have cut (g : Y → ℝ) (hg : g ∈ Submodule.span ℝ (range (M.submatrix r id).row)) :
        g v = 0 := by
      induction hg using Submodule.span_induction with
      | mem _ h => obtain ⟨x,rfl⟩ := h; exact off x
      | zero => rfl
      | add _ _ _ _ c d => simp [c,d]
      | smul _ _ _ c => simp [c]
    exact zero_ne_one ((cut _ mem).symm.trans on_)

namespace Frame

variable (f : Frame M (m+1)) (i : Fin (m+1))

abbrev minor (v : Y) : Matrix (f.Half i) {y // y ≠ v} ℝ :=
  M.submatrix Subtype.val Subtype.val

theorem off {v : Y} (col : f.p i = (reduce M).col v) (x : f.Half i) :
    M x.val v = 0 := by
  have e : reduce M x.val v = 0 := (congrFun col x.val).symm.trans x.property
  rw [← recover f.bits, e]; simp

theorem on_entry {v : Y} (col : f.p i = (reduce M).col v) :
    ∃ u, M u v = 1 := by
  by_contra! h
  refine f.indep.ne_zero i ?_
  rw [col]
  funext x
  simp [Matrix.col, reduce, (f.bits x v).resolve_right (h x)]

theorem smaller (iso : ∀ j, ¬ f.H.Adj i j) {v : Y}
    (col : f.p i = (reduce M).col v) (unit : ∀ j, f.q j v = if j = i then 1 else 0) :
    Extreme (f.minor i v) m := by
  have bits (x y) : f.minor i v x y = 0 ∨ f.minor i v x y = 1 := f.bits _ _
  have rows : Function.Injective (f.minor i v).row := by
    intro x x' h
    refine Subtype.ext (f.rows (funext fun y => ?_))
    by_cases e : y = v
    · subst y
      exact (f.off i col x).trans (f.off i col x').symm
    · exact congrFun h ⟨y,e⟩
  have cols : Function.Injective (f.minor i v).col := by
    intro y y' h
    exact Subtype.ext (f.delete_col i iso unit y.property y'.property fun x => congrFun h x)
  have rank : (f.minor i v).rank ≤ m := by
    obtain ⟨u,on_⟩ := f.on_entry i col
    have le := rank_cut (M := M) (fun x : f.Half i => x.val) (f.off i col) on_
    rw [f.rank] at le
    exact le_trans ((M.submatrix (fun x : f.Half i => x.val) id).rank_submatrix_le id
      (fun y : {y // y ≠ v} => y.val)) (Nat.le_of_lt_succ le)
  have pair : (2 * Fintype.card (f.Half i), Fintype.card {y // y ≠ v} + 1) ∈ front (m+1) := by
    obtain ⟨h,g⟩ := f.half_card i iso
    rw [h, ← g]
    have pos := Fintype.card_pos_iff.2 (show Nonempty Y from ⟨v⟩)
    rw [Fintype.card_subtype_compl (fun y => y = v), Fintype.card_subtype_eq,
      Nat.sub_add_cancel pos]
    exact f.pair
  obtain ⟨same,frontier⟩ := parent (sizes _ bits rows cols) rank pair
  exact ⟨bits,rows,cols,same,frontier⟩

end Frame

end SignProjection.Front.Parity
